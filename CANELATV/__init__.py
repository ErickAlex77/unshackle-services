import base64
import hashlib
import hmac
import json
import os
import re
import tempfile
import time
import uuid
import atexit
from http.cookiejar import CookieJar
from typing import Optional
from urllib.parse import urljoin, urlparse
from urllib.request import url2pathname

import click
import requests
from langcodes import Language

from unshackle.core.credential import Credential
from unshackle.core.manifests import HLS
from unshackle.core.service import Service
from unshackle.core.titles import Episode, Movie, Movies, Series, Title_T, Titles_T
from unshackle.core.tracks import Chapter, Tracks


class _FileAdapter(requests.adapters.BaseAdapter):
    """Adapter para que requests pueda leer file:// URLs (playlists limpias locales)."""

    def send(self, request, **kwargs):
        path = url2pathname(request.url[7:])  # strip 'file://'
        with open(path, "rb") as f:
            content = f.read()
        resp = requests.models.Response()
        resp.status_code = 200
        resp.headers["Content-Type"] = "application/vnd.apple.mpegurl"
        resp._content = content
        resp.encoding = "utf-8"
        return resp

    def close(self):
        pass


class CANELATV(Service):
    """
    Service code for canela.tv
    - Lógica de extracción de metadata profunda (_loc_title, _desc) restaurada.
    - Paginación explícita (while True) para episodios usando ID interno protegido contra bucles.
    - Detección basada en URN (urn:resource:catalog:tvseries|movie|tvepisode).
    - SSAI Condicional (1 pase directo).
    - Configuración remota previa a OAuth y Payload minimalista.

    Correcciones aplicadas:
    - client_secret leído directamente de la configuración (config.yaml).
    - Archivo temporal de SSAI eliminado tras su uso (mediante atexit).
    - Validación de respuestas OAuth, guest-token y device-reg.
    - res.json() ya no se llama dos veces en la misma expresión.
    - Selección del mejor audio por bitrate en lugar de tomar el último.
    - self.device eliminado (parámetro sin uso interno).
    - Imports innecesarios eliminados.
    - Lambda b64url convertida a método estático _b64url().
    - Cascada de endpoints ya no reintenta metadata_episode si ya se probó.
    - get_chapters() registra un aviso de debug en lugar de retornar en silencio.
    - "ipr" ahora es booleano True en lugar del string "true".
    - Variables internas renombradas al inglés para consistencia con el framework.
    - X-Device-Id ahora envía el JWT completo como lo requiere el servidor original.
    - Tiempos de JWT convertidos a enteros (estándar RFC 7519).
    """

    TITLE_RE = r"^(?:https?://?(?:www\.)?canela\.tv/(?P<type>movie|tvseries|tvepisode)/)?(?P<slug>[^/]+)"

    @staticmethod
    @click.command(name="CANELATV", short_help="https://canela.tv")
    @click.argument("title", type=str)
    @click.option("-m", "--movie", is_flag=True, default=False, help="Specify if it's a movie")
    @click.option("-d", "--device", type=str, default="web", help="Select device from the config file")
    @click.pass_context
    def cli(ctx, **kwargs):
        return CANELATV(ctx, **kwargs)

    def __init__(self, ctx, title, movie, device):
        super().__init__(ctx)
        self.title = title
        self.movie = movie
        # 'device' se conserva solo si la clase base o la CLI lo necesitan externamente;
        # no se usa en métodos internos, pero se mantiene por compatibilidad con la firma de cli().
        self.device = device

        if self.config is None:
            raise Exception("Config is missing!")

        self.device_id = str(uuid.uuid4())
        self.tracking_id = str(uuid.uuid4())
        self.api_config = {}
        self.geo = "us"
        self.oauth_token = None
        self.guest_token = None
        self.device_secret = None

        self.session.mount("file://", _FileAdapter())

    # ── Helpers de localización ──────────────────────────────────────────────

    @staticmethod
    def _loc_title(meta: dict) -> str:
        """Extrae el título iterando sobre los idiomas disponibles en 'lon'."""
        for lang in ("es-MX", "en-US", "es-AR"):
            for entry in meta.get("lon", []):
                if entry.get("lang") == lang and entry.get("n"):
                    return entry["n"]
        return meta.get("title") or meta.get("n") or meta.get("cnu") or "Desconocido"

    @staticmethod
    def _desc(meta: dict) -> str:
        """Extrae la sinopsis iterando sobre el arreglo 'syn'."""
        for item in meta.get("syn", []):
            if item.get("s"):
                return item["s"]
        return meta.get("description") or meta.get("synopsis") or ""

    @staticmethod
    def _b64url(data: dict) -> str:
        """Codifica un dict como segmento Base64-URL sin relleno (para JWT)."""
        return (
            base64.urlsafe_b64encode(json.dumps(data, separators=(",", ":")).encode())
            .decode()
            .rstrip("=")
        )

    def _ds_params(self, acl: str = "en", **extra) -> dict:
        """Parámetros base requeridos por la API Data-Store de Canela."""
        return {
            "reg": self.geo,
            "acl": acl,
            "dt": "web",
            "ipr": True,
            "client": "canela-canela-web",
            "pf": "main",
            **extra,
        }

    # ── Autenticación ────────────────────────────────────────────────────────

    def authenticate(
        self,
        cookies: Optional[CookieJar] = None,
        credential: Optional[Credential] = None,
    ) -> None:
        super().authenticate(cookies, credential)

        # 1. Configuración remota para obtener geo y tracking ID
        self.log.info("Obteniendo configuración remota...")
        try:
            config_res = self.session.get(
                self.config["endpoints"]["config"],
                params={"device": "web", "client": "canela-canela-web"},
            ).json()
            for item in config_res.get("config", []):
                self.api_config[item["key"]] = item["value"]
            self.geo = config_res.get("geo", {}).get("country", "US").lower()
            self.tracking_id = config_res.get("trackingId", self.tracking_id)
        except Exception:
            self.log.warning("Falló la obtención de configuración, usando defaults.")

        self.session.headers.update(
            {
                "User-Agent": self.config["client"]["web"]["user_agent"],
                "Origin": "https://www.canela.tv",
                "Referer": "https://www.canela.tv/",
                "x-client-id": self.api_config.get("xClientId", "canela-canela"),
                "x-tracking-id": self.tracking_id,
            }
        )

        # 2. Credenciales OAuth leídas desde config.yaml
        client_id = self.config.get("client_id")
        client_secret = self.config.get("client_secret")
        if not client_id or not client_secret:
            raise RuntimeError(
                "Faltan client_id o client_secret en config.yaml."
            )


        self.log.info("Iniciando autenticación OAuth con Canela TV...")
        res_oauth = self.session.post(
            url=self.config["endpoints"]["auth"],
            data={
                "client_id": client_id,
                "client_secret": client_secret,
                "grant_type": "client_credentials",
                "audience": "edge-service",
                "scope": "offline openid",
            },
        ).json()

        if "access_token" not in res_oauth:
            raise RuntimeError(
                f"OAuth falló: {res_oauth.get('error_description') or res_oauth}"
            )
        self.oauth_token = res_oauth["access_token"]

        res_guest = self.session.post(
            url=self.config["endpoints"]["guest_token"],
            json={"deviceId": self.device_id, "deviceName": "web"},
            headers={
                "Authorization": f"Bearer {self.oauth_token}",
                "Content-Type": "application/json",
            },
        ).json()

        guest_data = res_guest.get("data") or {}
        if "token" not in guest_data:
            raise RuntimeError(
                f"No se obtuvo guest token: {res_guest.get('message') or res_guest}"
            )
        self.guest_token = guest_data["token"]

        res_reg = self.session.post(
            url=self.config["endpoints"]["device_reg"],
            json={"uniqueId": self.device_id},
            headers={
                "Authorization": f"Bearer {self.oauth_token}",
                "X-Authorization": self.guest_token,
                "X-Client-Id": "canela-canela-web",
                "Content-Type": "text/plain;charset=UTF-8",
            },
        ).json()

        reg_data = res_reg.get("data") or {}
        if "secret" not in reg_data:
            raise RuntimeError(
                f"No se obtuvo device secret: {res_reg.get('message') or res_reg}"
            )
        self.device_secret = reg_data["secret"]

    # ── Extracción de Catálogo ───────────────────────────────────────────────

    def get_titles(self) -> Titles_T:
        match = re.match(self.TITLE_RE, self.title)
        slug = match.group("slug") if match else self.title
        url_type = match.group("type") if match else None

        info = None

        # Intento directo si la URL ya especifica el tipo
        if url_type == "tvepisode":
            res = self.session.get(
                self.config["endpoints"]["metadata_episode"].format(slug=slug),
                params=self._ds_params(),
            )
            if res.status_code == 200:
                raw = res.json()
                info = raw.get("data", raw)

        # Búsqueda en cascada usando URN endpoints.
        if not info:
            cascade_keys = ["metadata_series", "metadata_movie"]
            if url_type != "tvepisode":
                cascade_keys.append("metadata_episode")

            for ep_key in cascade_keys:
                res = self.session.get(
                    self.config["endpoints"][ep_key].format(slug=slug),
                    params=self._ds_params(),
                )
                if res.status_code == 200:
                    raw = res.json()
                    if "errors" not in raw.get("header", {}):
                        info = raw.get("data", raw)
                        break

        if not info:
            raise Exception("El título no se encontró en el catálogo.")

        urn = info.get("urn", "")
        is_movie = "urn:resource:catalog:movie" in urn
        is_single_episode = "urn:resource:catalog:tvepisode" in urn

        main_id = info.get("id") or info.get("cnu")
        main_title = self._loc_title(info)
        desc = self._desc(info)

        if is_movie:
            content_id = info.get("cnu") or info.get("id")
            return Movies(
                [
                    Movie(
                        id_=content_id,
                        service=self.__class__,
                        name=main_title,
                        description=desc,
                        year=None,
                        language=Language.get("es"),
                        data={},
                    )
                ]
            )

        elif is_single_episode:
            content_id = info.get("cnu") or info.get("id")
            sea_num = info.get("snum", 1)
            ep_num = info.get("epnum") or info.get("epNum", 0)
            return Series(
                [
                    Episode(
                        id_=content_id,
                        service=self.__class__,
                        title=main_title,
                        season=sea_num,
                        number=ep_num,
                        name=main_title,
                        description=desc,
                        year=None,
                        language=Language.get("es"),
                        data={},
                    )
                ]
            )

        else:
            episodes = []

            res_seasons = self.session.get(
                self.config["endpoints"]["seasons"].format(series_id=main_id),
                params=self._ds_params(
                    pageNumber=1, pageSize=30, sortBy="snum", sortOrder="asc"
                ),
            ).json()
            seasons = res_seasons.get("data", [])

            for season in seasons:
                season_id = season.get("id") or season.get("cnu")
                season_num = season.get("snum") or season.get("number") or 1
                if not season_id:
                    continue

                page = 1
                while True:
                    self.log.debug(
                        f"Paginando Season {season_num} - Page {page}..."
                    )
                    res_eps = self.session.get(
                        self.config["endpoints"]["episodes"].format(
                            series_id=main_id
                        ),
                        params=self._ds_params(
                            seasonId=season_id,
                            pageNumber=page,
                            pageSize=25,
                            sortBy="epz",
                            sortOrder="asc",
                        ),
                    ).json()

                    raw_list = res_eps.get("data", [])
                    if isinstance(raw_list, dict):
                        raw_list = (
                            raw_list.get("items", []) or raw_list.get("episodes", [])
                        )

                    if not raw_list:
                        break

                    for ep in raw_list:
                        ep_id = ep.get("cnu") or ep.get("id")
                        if not ep_id:
                            continue

                        ep_num = ep.get("epnum") or ep.get("epNum") or 0
                        ep_title = self._loc_title(ep)
                        ep_desc = self._desc(ep)

                        episodes.append(
                            Episode(
                                id_=ep_id,
                                service=self.__class__,
                                title=main_title,
                                season=season_num,
                                number=ep_num,
                                name=ep_title,
                                description=ep_desc,
                                year=None,
                                language=Language.get("es"),
                                data={},
                            )
                        )
                    
                    # Prevención de bucle infinito (comprobamos el tamaño de la página)
                    if len(raw_list) < 25:
                        break

                    page += 1

            return Series(episodes)

    # ── Tokens y Firmas ──────────────────────────────────────────────────────

    def _generate_device_jwt(self) -> str:
        """Genera un JWT HS256 firmado con el device_secret del dispositivo registrado."""
        # Se asegura de que el tiempo sea un número entero (RFC 7519)
        now = int(time.time())
        header = {"alg": "HS256", "typ": "JWT"}
        payload = {
            "deviceId": self.device_id,
            "aud": "playback-auth-service",
            "iat": now,
            "exp": now + 30,
        }
        segments = [self._b64url(header), self._b64url(payload)]

        raw_secret: str = self.device_secret or ""
        try:
            signing_key = base64.b64decode(raw_secret)
        except Exception:
            signing_key = raw_secret.encode("utf-8")

        signature = hmac.new(
            signing_key,
            ".".join(segments).encode(),
            hashlib.sha256,
        ).digest()
        return f"{'.'.join(segments)}.{base64.urlsafe_b64encode(signature).decode().rstrip('=')}"

    # ── Limpieza de Manifiestos (SSAI) ───────────────────────────────────────

    def _temp_file(self, content: str) -> str:
        """Escribe `content` en un archivo .m3u8 temporal y registra su eliminación.
        Devuelve la file:// URL del archivo."""
        fd, temp_path = tempfile.mkstemp(suffix=".m3u8")
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(content)

        def _safe_remove():
            try:
                os.unlink(temp_path)
            except OSError:
                pass

        atexit.register(_safe_remove)
        return f"file://{temp_path.replace(os.sep, '/')}"

    def _clean_ssai_media(self, media_url: str) -> str:
        """
        Limpia un media manifest SSAI (contiene segmentos .ts de contenido + anuncios).

        Canela TV mezcla anuncios y contenido en el mismo dominio CDN.
        La diferencia es el estado de encriptación:
          - Anuncios:   #EXT-X-KEY:METHOD=NONE  (sin cifrado, ruta /clear/)
          - Contenido:  #EXT-X-KEY:METHOD=AES-128 (cifrado, ruta /aes128/)

        Lógica:
          - Rastrear el modo actual (ad / content) según el último #EXT-X-KEY visto.
          - En modo "ad": descartar todos los segmentos y sus tags.
          - En modo "content": conservar todo.
          - #EXT-X-DISCONTINUITY: descartar (marca de corte SSAI, no necesaria).
          - Al inicio (antes del primer #EXT-X-KEY) se asume modo "ad" por precaución.
        """
        res = self.session.get(media_url)
        lines = res.text.splitlines()

        ad_mode = True          # conservador: descartar hasta ver KEY!=NONE
        tag_buffer: list[str] = []
        clean_lines: list[str] = []
        ad_segs = 0
        content_segs = 0

        for line in lines:
            text = line.strip()

            # Saltar marcadores de corte SSAI
            if text == "#EXT-X-DISCONTINUITY":
                tag_buffer = []
                continue

            if text.startswith("#EXT-X-KEY"):
                method_match = re.search(r'METHOD=([^,\s]+)', text)
                method = method_match.group(1) if method_match else "NONE"
                ad_mode = (method == "NONE")
                if not ad_mode:
                    tag_buffer = []
                    clean_lines.append(line)
                else:
                    tag_buffer = []
                continue

            if text and not text.startswith("#"):
                abs_url = text if text.startswith("http") else urljoin(media_url, text)
                if not ad_mode:
                    clean_lines.extend(tag_buffer)
                    clean_lines.append(abs_url)
                    content_segs += 1
                else:
                    ad_segs += 1
                tag_buffer = []

            elif text.startswith(("#EXTINF", "#EXT-X-MAP")):
                tag_buffer.append(line)

            else:
                if not ad_mode:
                    clean_lines.extend(tag_buffer)
                    clean_lines.append(line)
                tag_buffer = []

        self.log.debug(
            f"SSAI media clean: {content_segs} segs contenido, {ad_segs} segs anuncio eliminados"
        )
        return self._temp_file("\n".join(clean_lines))

    def _clean_ssai_master(self, master_url: str) -> str:
        """
        Limpia un master manifest SSAI de dos niveles:
        1. Descarga el master y localiza todas las sub-playlists de video y audio.
        2. Limpia cada sub-playlist individualmente (_clean_ssai_media).
        3. Reconstruye el master apuntando a file:// URLs limpias.
        Los I-frame playlists (EXT-X-I-FRAME-STREAM-INF) se omiten — no son
        necesarios para la descarga.
        """
        res = self.session.get(master_url)
        lines = res.text.splitlines()

        # Cache para no limpiar la misma sub-playlist dos veces
        _cache: dict[str, str] = {}

        def clean_sub(url: str) -> str:
            abs_url = url if url.startswith("http") else urljoin(master_url, url)
            if abs_url not in _cache:
                _cache[abs_url] = self._clean_ssai_media(abs_url)
            return _cache[abs_url]

        new_lines: list[str] = []
        for line in lines:
            text = line.strip()
            if not text:
                new_lines.append(line)
                continue

            # Omitir I-frame playlists (no usadas para descarga)
            if text.startswith("#EXT-X-I-FRAME-STREAM-INF"):
                continue

            if not text.startswith("#"):
                # URL de sub-playlist de video (línea tras EXT-X-STREAM-INF)
                new_lines.append(clean_sub(text))

            elif "URI=" in text and not text.startswith("#EXT-X-STREAM-INF"):
                # Tags con URI inline: EXT-X-MEDIA (audio), EXT-X-SESSION-DATA, etc.
                uri_match = re.search(r'URI="([^"]+)"', text)
                if uri_match:
                    orig_uri = uri_match.group(1)
                    clean_uri = clean_sub(orig_uri)
                    line = line.replace(f'URI="{orig_uri}"', f'URI="{clean_uri}"')
                new_lines.append(line)

            else:
                new_lines.append(line)

        self.log.debug(f"SSAI master: {len(_cache)} sub-playlists limpiadas")
        return self._temp_file("\n".join(new_lines))

    # ── Reproducción y Pistas ────────────────────────────────────────────────

    def get_tracks(self, title: Title_T) -> Tracks:
        device_jwt = self._generate_device_jwt()
        catalog_type = "movie" if isinstance(title, Movie) else "tvepisode"

        payload = {
            "deviceName": "web",
            "deviceId": self.device_id,
            "contentId": title.id,
            "contentTypeId": "vod",
            "catalogType": catalog_type,
            "mediaFormat": "hls",
            "drm": "none",
            "delivery": "streaming",
            "disableSsai": True,
            "deviceToken": device_jwt,
        }

        res_playback = self.session.post(
            self.config["endpoints"]["playback_auth"],
            headers={
                "Authorization": f"Bearer {self.oauth_token}",
                "X-Authorization": self.guest_token,
                "X-Device-Id": device_jwt,
                "X-Client-Id": "canela-canela-web",
                "Content-Type": "application/json",
            },
            json=payload,
        )
        if not res_playback.ok:
            self.log.debug(
                f"playback_auth {res_playback.status_code}: {res_playback.text[:500]}"
            )
        res_playback.raise_for_status()

        manifest_url = res_playback.json().get("data", {}).get("contentUrl")
        if not manifest_url:
            raise ValueError("No se pudo obtener la URL del manifiesto de reproducción.")

        # SSAI Condicional — limpieza en dos niveles (master → cada media manifest)
        if "ssaimanifest" in manifest_url.lower():
            clean_url = self._clean_ssai_master(manifest_url)
        else:
            clean_url = manifest_url

        tracks = HLS.from_url(url=clean_url, session=self.session).to_tracks(
            title.language
        )

        # Deduplicar pistas de video por (ancho, alto, bitrate)
        if hasattr(tracks, "videos"):
            seen: set = set()
            unique = []
            for v in tracks.videos:
                key = (
                    getattr(v, "width", 0),
                    getattr(v, "height", 0),
                    getattr(v, "bitrate", 0),
                )
                if key not in seen:
                    seen.add(key)
                    unique.append(v)
            if len(unique) < len(tracks.videos):
                self.log.debug(
                    f"Video dedup: {len(tracks.videos)} → {len(unique)} "
                    f"(eliminados {len(tracks.videos) - len(unique)} duplicados)"
                )
                tracks.videos[:] = unique

        for attr in ("audios", "audio"):
            audio_list = getattr(tracks, attr, None)
            if audio_list and len(audio_list) > 1:
                # Criterio 1: mayor bitrate declarado en el manifiesto.
                # Criterio 2 (desempate): posición más alta en la lista.
                # En HLS los streams se ordenan de menor a mayor calidad,
                # así que el último es el mejor cuando todos tienen el mismo
                # bitrate o ninguno lo declara (como en Canela TV).
                best = max(
                    enumerate(audio_list),
                    key=lambda ia: (getattr(ia[1], "bitrate", None) or 0, ia[0]),
                )[1]
                self.log.debug(
                    f"Audio seleccionado: idx={audio_list.index(best)} "
                    f"bitrate={getattr(best, 'bitrate', 'N/A')}"
                )
                audio_list[:] = [best]

        return tracks

    def get_chapters(self, title: Title_T) -> list[Chapter]:
        self.log.debug("get_chapters: no implementado para CanelaTV, retornando vacío.")
        return []
