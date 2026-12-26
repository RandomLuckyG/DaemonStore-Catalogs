#!/usr/bin/env python3
"""
DaemonStore-Catalogs Automated Scraper
1. PS5 DLPSGame scraper (ported directly from ProsperoApps/FDLPSTeam app/state/dlpsgame.js):
   Incrementally crawls https://dlpsgame.com/category/ps5/ + game pages, decodes base64
   data-payload release blocks, and outputs catalogs/ps5/dlps.json in DaemonStore format.
2. Switch scraper (ported from DoctorXGR/switch-store lib/romslab.mjs):
   Incrementally crawls https://romslab.com WordPress REST API + post pages and outputs
   catalogs/switch/switch.json in DaemonStore format.
"""

import argparse
import base64
import concurrent.futures
import datetime
import html as html_lib
import json
import pathlib
import re
import time
import urllib.error
import urllib.parse
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent

# dlpsgame.com expects full browser Accept/Accept-Language headers; romslab.com prefers simple UA
DLPS_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9",
}
ROMSLAB_HEADERS = {
    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
}

DLPS_SITE = "https://dlpsgame.com"
ROMSLAB_BASE = "https://romslab.com"

KNOWN_HOSTERS = (
    "1fichier.com", "vikingfile.com", "vik1ngf1le.online", "vik1ngfile.site",
    "datanodes.to", "datanodes.co", "datavaults.co", "filekeeper.net",
    "akirabox.com", "akirabox.to", "rootz.so", "mocha.my",
    "gofile.io", "mediafire.com", "pixeldrain.com", "buzzheavier.com",
    "transfer.it", "fileditchfiles.st", "itsfileditchfiles.st", "fileditchalbums.st",
    "theditch.st", "mega.nz", "rapidgator.net", "rg.to", "qiwi.gg",
    "send.cm", "workupload.com", "fuckingfast.co", "krakenfiles.com",
    "terabox.com", "1024tera.com", "archive.org", "ddownload.com",
    "katfile.com", "turbobit.net", "nitroflare.com", "hexload.com",
    "keep2share.cc", "k2s.cc", "link-vault.org", "filecrypt.cc",
    "filecrypt.co", "keeplinks.org", "keepshield.org", "shrinkearn.com",
    "ouo.io", "ouo.press", "dropbox.com", "drive.google.com",
)

FILE_EXT_RE = re.compile(r"\.(?:nsp|xci|nsz|nup|rar|zip|7z|r\d\d|z\d\d|\d{3})(?:\?|$)", re.I)
ANCHOR_RE = re.compile(r'<a\b[^>]*href=["\'](https?://[^"\']+)["\'][^>]*>([\s\S]{0,240}?)</a>', re.I)
TITLE_ID_RE = re.compile(r"\b([A-Z]{4}\d{5})\b")
SWITCH_TID_RE = re.compile(r"\b(0100[0-9A-F]{12})\b", re.I)
SIZE_RE = re.compile(r"(?:Size|File\s*Size)\s*[:\-]\s*([0-9]+(?:\.[0-9]+)?\s*(?:GB|MB|KB))", re.I)
REGION_RE = re.compile(r"<dt>\s*Region\s*:\s*</dt>\s*<dd[^>]*>([^<]+)</dd>", re.I)
GUIDE_RE = re.compile(r"(?:downloadgameps3\.(?:net|com)/guide-|(?:^|//)(?:[^/]*\.)?(?:predb\.net|xrel\.to|youtube\.com|youtu\.be|store\.playstation\.com)/)", re.I)


TRACKING_PARAMS = {
    "utm_source", "utm_medium", "utm_campaign", "utm_term", "utm_content",
    "fbclid", "gclid", "mc_cid", "mc_eid", "ref", "referrer",
}


def canonical_url(url: str) -> str:
    """Normalize a download URL for deduplication without stripping meaningful IDs (e.g. 1fichier ?id)."""
    u = (url or "").strip()
    try:
        p = urllib.parse.urlsplit(u)
    except Exception:
        return u.lower()
    host = (p.hostname or "").lower().removeprefix("www.")
    port = f":{p.port}" if p.port and ((p.scheme == "http" and p.port != 80) or (p.scheme == "https" and p.port != 443)) else ""
    path = p.path.rstrip("/") or "/"
    # Keep raw query if it has no '=' (e.g. 1fichier.com/?7ph219lqtsh2i7hkrsxh)
    if p.query and "=" not in p.query:
        query = p.query
    elif p.query:
        pairs = urllib.parse.parse_qsl(p.query, keep_blank_values=True)
        filtered = [(k, v) for k, v in pairs if k.lower() not in TRACKING_PARAMS]
        filtered.sort()
        query = urllib.parse.urlencode(filtered)
    else:
        query = ""
    # Preserve meaningful fragments (e.g. MEGA decryption keys / #!id!key)
    frag = f"#{p.fragment}" if p.fragment and (
        host.endswith("mega.nz") or host.endswith("mega.co.nz") or "!" in p.fragment or len(p.fragment) >= 8
    ) else ""
    return f"{host}{port}{path}" + (f"?{query}" if query else "") + frag


def merge_download_links(existing_links: list[dict], new_links: list[dict]) -> list[dict]:
    """Merge new links into existing links, deduplicating by canonical URL and updating better labels/metadata."""
    merged: list[dict] = []
    by_key: dict[str, int] = {}
    for l in (existing_links or []):
        if not isinstance(l, dict) or not l.get("url"):
            continue
        k = canonical_url(l["url"])
        if k in by_key:
            continue
        by_key[k] = len(merged)
        merged.append(dict(l))
    for l in (new_links or []):
        if not isinstance(l, dict) or not l.get("url"):
            continue
        k = canonical_url(l["url"])
        if k in by_key:
            cur = merged[by_key[k]]
            # Upgrade generic/shorter label or missing metadata without duplicating the entry
            new_name = (l.get("name") or "").strip()
            cur_name = (cur.get("name") or "").strip()
            if new_name and (not cur_name or len(new_name) > len(cur_name)):
                cur["name"] = new_name
            for fld in ("version", "size"):
                if l.get(fld) and not cur.get(fld):
                    cur[fld] = l[fld]
            if l.get("kind") and cur.get("kind") in ("", "base") and l["kind"] != "base":
                cur["kind"] = l["kind"]
        else:
            by_key[k] = len(merged)
            merged.append(dict(l))
    return merged


def merge_package(old_pkg: dict | None, new_pkg: dict) -> dict:
    """Merge an updated game entry into an existing one, preserving & deduplicating all download links."""
    if not old_pkg:
        out = dict(new_pkg)
        out["downloadLinks"] = merge_download_links([], out.get("downloadLinks") or [])
        return out
    out = dict(old_pkg)
    for k, v in new_pkg.items():
        if k == "downloadLinks":
            continue
        if v:
            out[k] = v
    # Merge formats list without duplicates
    if old_pkg.get("formats") or new_pkg.get("formats"):
        fmts = []
        for src in (old_pkg.get("formats", ""), new_pkg.get("formats", "")):
            for f in str(src).split(","):
                f = f.strip()
                if f and f not in fmts:
                    fmts.append(f)
        if fmts:
            out["formats"] = ",".join(fmts)
    out["downloadLinks"] = merge_download_links(old_pkg.get("downloadLinks") or [], new_pkg.get("downloadLinks") or [])
    return out


def strip_tags(s: str) -> str:
    return re.sub(r"\s+", " ", html_lib.unescape(re.sub(r"<[^>]*>", " ", s or ""))).strip()


def http_get(url: str, headers: dict, timeout: int = 20, retries: int = 4, referer: str = "") -> tuple[int, dict, bytes]:
    hdrs = dict(headers)
    if referer:
        hdrs["Referer"] = referer
    last = (0, {}, b"")
    for attempt in range(retries):
        req = urllib.request.Request(url, headers=hdrs)
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return r.status, {k.lower(): v for k, v in r.headers.items()}, r.read()
        except urllib.error.HTTPError as e:
            ehdrs = {k.lower(): v for k, v in (e.headers.items() if e.headers else [])}
            last = (e.code, ehdrs, e.read())
            if e.code == 429 and attempt + 1 < retries:
                ra = ehdrs.get("retry-after", "")
                wait = min(60.0, max(12.0, float(ra))) if ra.isdigit() else (12.0 * (attempt + 1))
                print(f"  [429] Rate limited on {url} — waiting {wait:.0f}s (retry {attempt + 1}/{retries - 1})...", flush=True)
                time.sleep(wait)
                continue
            if e.code in (500, 502, 503, 504) and attempt + 1 < retries:
                time.sleep(2.5 * (attempt + 1))
                continue
            return last
        except Exception:
            if attempt + 1 < retries:
                time.sleep(2.0 * (attempt + 1))
                continue
            raise
    return last


# =============================================================================
# 1. DLPSGame Scraper (exact parsing logic from ProsperoApps/FDLPSTeam dlpsgame.js)
# =============================================================================

def dlps_parse_category(page_html: str) -> tuple[list[dict], int]:
    games = []
    pat = re.compile(
        r'<h2 class="post-title entry-title">\s*<a href="([^"]+)"[^>]*>([\s\S]*?)</a>'
        r'[\s\S]*?(?=<div class="post bar hentry">|<div class="blog-pager|$)',
        re.I,
    )
    for m in pat.finditer(page_html):
        url = html_lib.unescape(m.group(1)).strip()
        slug = urllib.parse.unquote(url.rstrip("/").split("/")[-1])
        title = strip_tags(m.group(2))
        m_img = re.search(r'<img[^>]*\ssrc="([^"]+)"', m.group(0), re.I)
        cover = html_lib.unescape(m_img.group(1)).strip() if m_img else ""
        if slug and title:
            games.append({"url": url, "slug": slug, "title": title, "cover": cover})
    pages = [int(x) for x in re.findall(r"/category/ps5/page/(\d+)/", page_html)]
    last_page = max(pages) if pages else 1
    return games, last_page


def dlps_heading_before(page_html: str, idx: int) -> str:
    chunk = page_html[max(0, idx - 1500):idx]
    chunk = re.sub(r"<script[\s\S]*?</script>", " ", chunk, flags=re.I)
    before = strip_tags(chunk)
    matches = re.findall(r"[A-Z]{4}\d{5}\s*[–-][^\n]*?(?=\s*Link Download|$)", before)
    return matches[-1].strip() if matches else ""


def dlps_parse_release(payload_b64: str, heading: str = "") -> dict:
    try:
        pad = "=" * ((4 - len(payload_b64.strip()) % 4) % 4)
        dec = base64.b64decode(payload_b64.strip() + pad).decode("utf-8", errors="ignore")
    except Exception:
        return {}

    paragraphs = []
    for pm in re.finditer(r"<p>[\s\S]*?</p>", dec, re.I):
        phtml = pm.group(0)
        ptext = strip_tags(phtml)
        plinks = []
        for am in re.finditer(r'<a [^>]*href="([^"]+)"[^>]*>([\s\S]*?)</a>', phtml, re.I):
            plinks.append((html_lib.unescape(am.group(1)).strip(), strip_tags(am.group(2))))
        paragraphs.append((ptext, plinks))

    links = []
    for ptext, plinks in paragraphs:
        if re.match(r"^Tested with", ptext, re.I):
            continue
        colon = ptext.find(":")
        group = ptext[:colon].strip() if colon > 0 else ""
        for url, label in plinks:
            if not re.match(r"^https?://", url, re.I) or GUIDE_RE.search(url):
                continue
            # Merge duplicate URLs under multiple host labels on the same paragraph (FDLPSTeam behavior)
            same = next((x for x in links if x["url"] == url and x["group"] == group), None)
            if same:
                parts = [p for p in same["label"].split(" – ") if p]
                if label and label not in parts:
                    parts.append(label)
                    same["label"] = " – ".join(parts)
                continue
            links.append({"label": label, "url": url, "group": group})

    def find_field(regex: str) -> str:
        for ptext, _ in paragraphs:
            mm = re.search(regex, ptext, re.I)
            if mm:
                return mm.group(1).strip()
        return ""

    heading_text = strip_tags(heading)
    all_text = " ".join(p for p, _ in paragraphs)
    m_id = TITLE_ID_RE.search(heading_text) or TITLE_ID_RE.search(all_text)
    tid = m_id.group(1).upper() if m_id else ""
    m_tag = re.search(r"\(([^)]*)\)\s*$", heading_text)
    tag = m_tag.group(1).strip() if m_tag else ""
    region = find_field(r"^REGION:\s*(.+)$")
    if not region and tid:
        region = find_field(rf"^{re.escape(tid)}\s*[–-]\s*(.+)$")
    game_line = next((p for p, _ in paragraphs if re.match(r"^Game\b", p, re.I)), "")
    if not game_line:
        game_line = next((p for p, _ in paragraphs if re.search(r"\(v[\d.]+\)", p, re.I)), "")
    m_ver = re.search(r"\((v?[\d.]+(?:/[^)]*)?)\)", game_line, re.I)
    version = m_ver.group(1).lstrip("vV") if m_ver else ""
    size = find_field(r"^SIZE:\s*(.+)$")
    firmware = find_field(r"^FW REQUIRED:\s*(.+)$") or find_field(r"^(Works on\b.*)$")
    password = find_field(r"^Password:\s*(.+)$")
    languages = find_field(r"^(?:Screen )?Languages?\s*:\s*(.+)$")

    return {
        "id": tid,
        "heading": heading_text,
        "tag": tag,
        "region": region,
        "version": version,
        "size": size,
        "firmware": firmware,
        "password": password,
        "languages": languages,
        "links": links,
    }


def dlps_parse_game(page_html: str, fallback_title: str, fallback_cover: str, slug: str) -> dict | None:
    m_h1 = re.search(r"<h1[^>]*>([\s\S]*?)</h1>", page_html, re.I)
    title = strip_tags(m_h1.group(1)) if m_h1 else fallback_title

    m_og = re.search(r'<meta\s+property="og:image"\s+content="([^"]+)"', page_html, re.I)
    cover = html_lib.unescape(m_og.group(1)).strip() if m_og else fallback_cover

    fields = {}
    cells = [strip_tags(m.group(1)) for m in re.finditer(r"<td[^>]*>([\s\S]*?)</td>", page_html, re.I)]
    for i in range(0, len(cells) - 1):
        k = cells[i].upper()
        if k in ("NAME", "LANGUAGE", "RELEASE", "GENRE") and k not in fields:
            fields[k] = cells[i + 1]

    releases = []
    for m in re.finditer(r'data-payload="([^"]+)"', page_html):
        rel = dlps_parse_release(m.group(1), dlps_heading_before(page_html, m.start()))
        if rel and rel.get("links"):
            releases.append(rel)

    if not releases:
        return None

    # Convert FDLPSTeam releases into DaemonStore package schema
    download_links = []
    seen_urls = set()
    tid = ""
    region = ""
    version = ""
    size = ""
    firmware = ""
    password = ""
    fmts = []

    for rel in releases:
        if not tid and rel["id"]:
            tid = rel["id"]
        if not region and rel["region"]:
            region = rel["region"]
        if not version and rel["version"]:
            version = rel["version"]
        if not size and rel["size"]:
            size = rel["size"]
        if not firmware and rel["firmware"]:
            firmware = rel["firmware"]
        if not password and rel["password"]:
            password = rel["password"]

        tag_prefix = f"({rel['tag']}) " if rel["tag"] else ""
        if rel["tag"] and rel["tag"].upper() not in fmts:
            fmts.append(rel["tag"].upper())

        for l in rel["links"]:
            url = l["url"]
            grp = l["group"]
            lbl = l["label"]
            hay = f"{grp} {lbl} {rel['heading']}".lower()
            kind = "dlc" if "dlc" in hay else ("update" if ("update" in hay or "patch" in hay or "fix" in hay or "backport" in hay) else "base")
            name_parts = [p for p in (tag_prefix.strip(), grp, lbl) if p]
            name = " - ".join(name_parts) if name_parts else "Download"
            key = (url, name)
            if key in seen_urls:
                continue
            seen_urls.add(key)
            for fmt_kw in ("FPKG", "EXFAT", "FFPKG", "ZSTD", "PFS", "DUMP"):
                if fmt_kw.lower() in hay and fmt_kw not in fmts:
                    fmts.append(fmt_kw)
            download_links.append({
                "name": name,
                "url": url,
                "kind": kind,
                "version": rel["version"],
                "size": rel["size"],
            })

    if not download_links:
        return None

    desc_lines = []
    if region:
        desc_lines.append(f"Region: {region}")
    if firmware:
        desc_lines.append(f"Firmware: {firmware}")
    if size:
        desc_lines.append(f"Size: {size}")
    if fields.get("GENRE"):
        desc_lines.append(f"Genre: {fields['GENRE']}")
    if fields.get("LANGUAGE"):
        desc_lines.append(f"Language: {fields['LANGUAGE']}")
    if fields.get("RELEASE"):
        desc_lines.append(f"Release Date: {fields['RELEASE']}")
    if password:
        desc_lines.append(f"Password: {password}")

    return {
        "slug": slug,
        "title": fields.get("NAME") or title,
        "titleId": tid,
        "category": "game",
        "version": version,
        "region": region,
        "firmware": firmware,
        "size": size,
        "formats": ",".join(fmts),
        "posterUrl": cover,
        "description": "\n".join(desc_lines),
        "downloadLinks": download_links,
    }


def sync_dlps(max_pages: int, max_games: int, crawl_all: bool = False, chunk_pages: int = 10) -> None:
    mode_lbl = f"ALL PAGES (chunks of {chunk_pages})" if crawl_all else f"max_pages={max_pages}, max_games={max_games}"
    print(f"=== Syncing PS5 DLPSGame via FDLPSTeam scraper ({DLPS_SITE}/category/ps5/, {mode_lbl}) ===", flush=True)
    dst = ROOT / "catalogs" / "ps5" / "dlps.json"
    dst.parent.mkdir(parents=True, exist_ok=True)

    existing_by_slug = {}
    existing_by_tid = {}
    existing_order = []
    cursor_next = 3
    if dst.exists():
        try:
            old = json.loads(dst.read_text(encoding="utf-8"))
            cur = old.get("syncCursor") or {}
            if isinstance(cur.get("nextPage"), int) and cur["nextPage"] >= 3:
                cursor_next = cur["nextPage"]
            for pkg in old.get("packages", []):
                sl = pkg.get("slug")
                if sl:
                    existing_by_slug[sl] = pkg
                    existing_order.append(sl)
                    if pkg.get("titleId"):
                        existing_by_tid[pkg["titleId"].upper()] = sl
        except Exception as e:
            print(f"  [WARN] Could not load existing dlps.json: {e}", flush=True)

    print(f"  Loaded {len(existing_by_slug)} existing scraped DLPSGame titles (cursor nextPage={cursor_next})", flush=True)

    discovered_top = []
    slug_alias = {}

    def save_dlps(next_pg: int, total_pg: int) -> int:
        final_slugs = []
        used = set()
        for g in discovered_top:
            sl = slug_alias.get(g["slug"], g["slug"])
            if sl in existing_by_slug and sl not in used:
                final_slugs.append(sl)
                used.add(sl)
        for sl in existing_order:
            if sl in existing_by_slug and sl not in used:
                final_slugs.append(sl)
                used.add(sl)
        for sl in existing_by_slug:
            if sl not in used:
                final_slugs.append(sl)
                used.add(sl)
        packages = []
        for sl in final_slugs:
            p = dict(existing_by_slug[sl])
            p["downloadLinks"] = merge_download_links([], p.get("downloadLinks") or [])
            packages.append(p)
        if not packages:
            return 0
        out_obj = {
            "name": "DLPSGAME",
            "lastUpdated": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "syncCursor": {"nextPage": next_pg, "totalPages": total_pg},
            "packages": packages,
        }
        dst.write_text(json.dumps(out_obj, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
        return len(packages)

    def fetch_games_batch(games_list: list[dict], force_refresh_count: int, budget: int, next_pg: int, total_pg: int) -> tuple[int, bool]:
        all_needed = []
        for idx, g in enumerate(games_list):
            if idx < force_refresh_count or g["slug"] not in existing_by_slug or not existing_by_slug[g["slug"]].get("downloadLinks"):
                all_needed.append(g)
        truncated = bool(budget > 0 and len(all_needed) > budget)
        to_fetch = all_needed[:budget] if budget > 0 else all_needed
        if not to_fetch:
            return 0, False
        print(f"  Fetching {len(to_fetch)} DLPSGame pages (polite 1.15s spacing)...", flush=True)
        updated = 0
        for idx, g in enumerate(to_fetch, 1):
            time.sleep(1.15)
            try:
                st, _, raw = http_get(g["url"], DLPS_HEADERS, timeout=20, referer=f"{DLPS_SITE}/category/ps5/")
                if st != 200:
                    print(f"  [WARN] {g['slug']}: HTTP {st}", flush=True)
                    continue
                pkg = dlps_parse_game(raw.decode("utf-8", errors="ignore"), g["title"], g["cover"], g["slug"])
                if pkg:
                    target_slug = g["slug"]
                    if target_slug not in existing_by_slug and pkg.get("titleId") and pkg["titleId"].upper() in existing_by_tid:
                        target_slug = existing_by_tid[pkg["titleId"].upper()]
                        pkg["slug"] = target_slug
                    slug_alias[g["slug"]] = target_slug
                    merged = merge_package(existing_by_slug.get(target_slug), pkg)
                    existing_by_slug[target_slug] = merged
                    if merged.get("titleId"):
                        existing_by_tid[merged["titleId"].upper()] = target_slug
                    updated += 1
            except Exception as e:
                print(f"  [WARN] {g['slug']}: {e}", flush=True)
            if idx % 20 == 0 or idx == len(to_fetch):
                print(f"  Progress: {idx}/{len(to_fetch)} fetched ({updated} valid)", flush=True)
            if idx % 40 == 0:
                save_dlps(next_pg, total_pg)
        return updated, truncated

    def scan_pages(page_nums: list[int]) -> tuple[list[dict], int, int]:
        found = []
        seen = set()
        last_page_seen = 1
        last_ok = 0
        for pno in page_nums:
            url = f"{DLPS_SITE}/category/ps5/" if pno == 1 else f"{DLPS_SITE}/category/ps5/page/{pno}/"
            st, _, raw = http_get(url, DLPS_HEADERS, timeout=25)
            if st != 200:
                print(f"  [WARN] Category page {pno}: HTTP {st}", flush=True)
                break
            games, lp = dlps_parse_category(raw.decode("utf-8", errors="ignore"))
            if lp > last_page_seen:
                last_page_seen = lp
            if not games:
                break
            for g in games:
                if g["slug"] not in seen:
                    seen.add(g["slug"])
                    found.append(g)
            last_ok = pno
            print(f"  Page {pno}/{last_page_seen}: {len(games)} games (chunk total: {len(found)})", flush=True)
            if pno >= last_page_seen:
                break
            time.sleep(1.8)
        return found, last_page_seen, last_ok

    # Step 1: Always scan pages 1..min(2, max_pages) for newest releases & link updates
    top_count = 2 if (crawl_all or max_pages >= 2) else max(1, max_pages)
    top_games, last_page, _ = scan_pages(list(range(1, top_count + 1)))
    discovered_top.extend(top_games)
    total_updated = 0
    rem_budget = 0 if crawl_all else max_games

    if top_games:
        refresh_n = min(20, len(top_games)) if (crawl_all or max_games >= 20) else len(top_games)
        got, _ = fetch_games_batch(top_games, refresh_n, rem_budget, cursor_next, last_page)
        total_updated += got
        if not crawl_all:
            rem_budget = max(0, rem_budget - got)
        save_dlps(cursor_next, last_page)

    # Step 2: Advance through deeper archive pages in polite chunks, saving after every chunk
    if last_page >= 3 and (crawl_all or (max_pages > top_count and rem_budget > 0)):
        start_pg = 3 if crawl_all else cursor_next
        if start_pg > last_page:
            start_pg = 3
        end_limit = last_page if crawl_all else min(last_page, start_pg + (max_pages - top_count) - 1)
        cur_pg = start_pg
        while cur_pg <= end_limit:
            chunk_end = min(end_limit, cur_pg + max(1, chunk_pages) - 1)
            print(f"\n  --- DLPS Chunk: pages {cur_pg}..{chunk_end} / {last_page} ---", flush=True)
            chunk_games, lp2, last_ok = scan_pages(list(range(cur_pg, chunk_end + 1)))
            if lp2 > last_page:
                last_page = lp2
                if crawl_all:
                    end_limit = last_page
            next_after = (last_ok + 1) if last_ok >= cur_pg else cur_pg
            if next_after > last_page:
                next_after = 3
            truncated = False
            if chunk_games:
                got, truncated = fetch_games_batch(chunk_games, 0, rem_budget, next_after, last_page)
                total_updated += got
                if not crawl_all:
                    rem_budget = max(0, rem_budget - got)
            cursor_next = cur_pg if truncated else next_after
            total_saved = save_dlps(cursor_next, last_page)
            print(f"  [CHECKPOINT] Saved {total_saved} DLPS titles (nextPage={cursor_next}/{last_page})", flush=True)
            if last_ok < cur_pg:
                print("  [WARN] Stopping deeper chunks for this run after repeated HTTP errors; next run resumes cleanly.", flush=True)
                break
            cur_pg = last_ok + 1
            if not crawl_all and rem_budget <= 0:
                break
            if cur_pg <= end_limit:
                print("  Cooling down 15s before next chunk...", flush=True)
                time.sleep(15.0)

    total_saved = save_dlps(cursor_next, last_page)
    if total_saved:
        print(f"  [OK] Wrote {dst} ({total_saved} titles, {total_updated} refreshed/added, nextPage={cursor_next}/{last_page})", flush=True)
    else:
        print("  [WARN] No DLPSGame packages parsed — keeping existing file unchanged", flush=True)


# =============================================================================
# 2. Switch Scraper (DoctorXGR/switch-store romslab.mjs)
# =============================================================================

def is_known_hoster(url: str) -> bool:
    try:
        h = (urllib.parse.urlparse(url).hostname or "").lower().removeprefix("www.")
    except Exception:
        return False
    if not h or h in ("romslab.com", "repacklab.com", "feedburner.com", "x.com", "twitter.com", "facebook.com"):
        return False
    for d in KNOWN_HOSTERS:
        if h == d or h.endswith("." + d):
            return True
    return bool(FILE_EXT_RE.search(url))


def clean_switch_title(raw_title: str) -> tuple[str, list[str]]:
    t = html_lib.unescape(raw_title or "").strip()
    fmts = [f for f in ("NSP", "XCI", "NSZ", "NUP") if re.search(rf"\b{f}\b", t, re.I)]
    t = re.sub(r"\s*(?:Nintendo\s+)?Switch\s+(?:NSP|XCI|NSZ|NUP)(?:\s*/\s*(?:NSP|XCI|NSZ|NUP))*\s*(?:Free\s+Download|ROM|Download)?.*$", "", t, flags=re.I)
    t = re.sub(r"\s*Free\s+Download\s*$", "", t, flags=re.I)
    t = re.sub(r"\s+", " ", t).strip(" -–|")
    return (t or raw_title), (fmts or ["NSP"])


def is_switch_post(post: dict) -> bool:
    slug = (post.get("slug") or "").lower()
    title = html_lib.unescape((post.get("title") or {}).get("rendered") or "")
    if re.search(r"ps5|ps4|ps3|ps2|ps1|retro|pc-?games?|emulator|android", slug):
        return False
    return ("switch" in slug) and (
        bool(re.search(r"nsp|xci|nsz|nup", slug)) or bool(re.search(r"\b(?:NSP|XCI|NSZ|NUP)\b", title))
    )


def classify_switch_kind(label: str, url: str) -> str:
    hay = f"{label} {urllib.parse.unquote(url)}".lower()
    if re.search(r"\bdlc\b|dlc'?s|add-?on|season\s*pass", hay):
        return "dlc"
    if re.search(r"\bupdate\b|\bpatch\b|\bv\d+\.\d+", hay):
        return "update"
    return "base"


def fetch_switch_post(post_url: str) -> dict:
    st, _, raw = http_get(post_url, ROMSLAB_HEADERS, timeout=18)
    if st != 200:
        return {"links": [], "region": "", "size": "", "tid": "", "version": "", "cover": ""}
    page = raw.decode("utf-8", errors="ignore")

    links = []
    seen = set()
    for href, raw_lbl in ANCHOR_RE.findall(page):
        href = html_lib.unescape(href).strip()
        if href in seen or not is_known_hoster(href):
            continue
        seen.add(href)
        lbl = strip_tags(raw_lbl)
        kind = classify_switch_kind(lbl, href)
        host = (urllib.parse.urlparse(href).hostname or "").lower().removeprefix("www.")
        name = lbl if (lbl and lbl.lower() not in ("download", "download here", "click here", "link")) else f"{kind.upper()} - {host}"
        links.append({"name": name, "url": href, "kind": kind})

    m_reg = REGION_RE.search(page)
    region = html_lib.unescape(m_reg.group(1)).strip().upper() if m_reg else ""
    if len(region) > 20:
        region = ""
    m_sz = SIZE_RE.search(page)
    size_str = m_sz.group(1).strip() if m_sz else ""
    m_tid = SWITCH_TID_RE.search(page)
    tid = m_tid.group(1).upper() if m_tid else ""
    m_og = re.search(r'<meta\s+property=["\']og:image["\']\s+content=["\']([^"\']+)["\']', page, re.I)
    cover = html_lib.unescape(m_og.group(1)).strip() if m_og else ""

    version = ""
    for l in links:
        if l["kind"] == "update":
            mv = re.search(r"v?(\d+(?:\.\d+)+)", f"{l['name']} {urllib.parse.unquote(l['url'])}", re.I)
            if mv:
                version = mv.group(1)
                break

    return {"links": links, "region": region, "size": size_str, "tid": tid, "version": version, "cover": cover}


def fetch_media_map(media_ids: list[int]) -> dict[int, str]:
    out = {}
    uniq = sorted({int(i) for i in media_ids if i and int(i) > 0})
    for i in range(0, len(uniq), 25):
        chunk = ",".join(str(x) for x in uniq[i:i + 25])
        st, _, raw = http_get(f"{ROMSLAB_BASE}/wp-json/wp/v2/media?include={chunk}&per_page=25&_fields=id,source_url", ROMSLAB_HEADERS, timeout=20)
        if st != 200:
            continue
        try:
            for m in json.loads(raw.decode("utf-8")):
                if m.get("id") and m.get("source_url"):
                    out[int(m["id"])] = m["source_url"]
        except Exception:
            pass
    return out


def sync_switch(max_pages: int, max_posts: int, crawl_all: bool = False, chunk_pages: int = 20) -> None:
    mode_lbl = f"ALL PAGES (chunks of {chunk_pages})" if crawl_all else f"max_pages={max_pages}, max_posts={max_posts}"
    print(f"\n=== Syncing Switch catalog from {ROMSLAB_BASE} ({mode_lbl}) ===", flush=True)
    dst = ROOT / "catalogs" / "switch" / "switch.json"
    dst.parent.mkdir(parents=True, exist_ok=True)

    existing_by_wp = {}
    cursor_next = 4
    if dst.exists():
        try:
            old = json.loads(dst.read_text(encoding="utf-8"))
            cur = old.get("syncCursor") or {}
            if isinstance(cur.get("nextPage"), int) and cur["nextPage"] >= 4:
                cursor_next = cur["nextPage"]
            for pkg in old.get("packages", []):
                wp_id = pkg.get("wpId")
                if wp_id:
                    existing_by_wp[int(wp_id)] = pkg
        except Exception as e:
            print(f"  [WARN] Could not load existing switch.json: {e}", flush=True)

    print(f"  Loaded {len(existing_by_wp)} existing Switch titles (cursor nextPage={cursor_next})", flush=True)

    def save_switch(next_pg: int, total_pg: int) -> int:
        packages = []
        for k in sorted(existing_by_wp.keys(), reverse=True):
            p = dict(existing_by_wp[k])
            p["downloadLinks"] = merge_download_links([], p.get("downloadLinks") or [])
            packages.append(p)
        out_obj = {
            "name": "Switch Library",
            "lastUpdated": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "syncCursor": {"nextPage": next_pg, "totalPages": total_pg},
            "packages": packages,
        }
        dst.write_text(json.dumps(out_obj, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
        return len(packages)

    def needs_switch_fetch(p: dict) -> bool:
        prev = existing_by_wp.get(int(p["id"]))
        if not prev or not prev.get("downloadLinks"):
            return True
        mod = p.get("modified") or ""
        prev_mod = prev.get("modified") or ""
        return bool(mod and mod != prev_mod)

    def process_posts(posts_list: list[dict], budget: int) -> int:
        to_fetch = [p for p in posts_list if needs_switch_fetch(p)]
        if budget > 0:
            to_fetch = to_fetch[:budget]
        if not to_fetch:
            return 0
        print(f"  Fetching post pages for {len(to_fetch)} new/modified Switch titles...", flush=True)
        media_map = fetch_media_map([p.get("featured_media", 0) for p in to_fetch])

        def process_one(post: dict) -> tuple[int, dict | None]:
            wp_id = int(post["id"])
            det = fetch_switch_post(post["link"])
            if not det["links"]:
                return wp_id, None
            clean_t, fmts = clean_switch_title((post.get("title") or {}).get("rendered") or post.get("slug", ""))
            cover = media_map.get(int(post.get("featured_media") or 0)) or det["cover"]
            desc_parts = [f"Format: {' / '.join(fmts)}"]
            if det["region"]:
                desc_parts.append(f"Region: {det['region']}")
            if det["size"]:
                desc_parts.append(f"Size: {det['size']}")
            if post.get("modified") or post.get("date"):
                desc_parts.append(f"Updated: {(post.get('modified') or post.get('date'))[:10]}")
            pkg = {
                "wpId": wp_id,
                "modified": post.get("modified") or post.get("date") or "",
                "title": f"{clean_t} [{'/'.join(fmts)}]",
                "titleId": det["tid"] or f"SW{wp_id}",
                "category": "game",
                "version": det["version"],
                "region": det["region"],
                "size": det["size"],
                "posterUrl": cover,
                "description": "\n".join(desc_parts),
                "downloadLinks": det["links"],
            }
            return wp_id, pkg

        added = 0
        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as ex:
            futs = [ex.submit(process_one, p) for p in to_fetch]
            for idx, fut in enumerate(concurrent.futures.as_completed(futs), 1):
                try:
                    wp_id, pkg = fut.result()
                    if pkg:
                        existing_by_wp[wp_id] = merge_package(existing_by_wp.get(wp_id), pkg)
                        added += 1
                except Exception as e:
                    print(f"  [WARN] Post fetch error: {e}", flush=True)
                if idx % 25 == 0 or idx == len(to_fetch):
                    print(f"  Progress: {idx}/{len(to_fetch)} checked ({added} merged/added)", flush=True)
        return added

    def scan_wp_pages(page_nums: list[int]) -> tuple[list[dict], int, int]:
        found = []
        total_pages = 1
        last_ok = 0
        for pno in page_nums:
            q = urllib.parse.urlencode({
                "per_page": "25",
                "page": str(pno),
                "_fields": "id,slug,link,title,date,modified,featured_media",
            })
            st, hdrs, raw = http_get(f"{ROMSLAB_BASE}/wp-json/wp/v2/posts?{q}", ROMSLAB_HEADERS, timeout=25)
            if st == 400:
                last_ok = pno
                break
            if st != 200:
                print(f"  [WARN] Page {pno}: HTTP {st}", flush=True)
                break
            posts = json.loads(raw.decode("utf-8"))
            if not posts:
                last_ok = pno
                break
            sw_posts = [p for p in posts if is_switch_post(p)]
            found.extend(sw_posts)
            tp = int(hdrs.get("x-wp-totalpages", "1") or "1")
            if tp > total_pages:
                total_pages = tp
            last_ok = pno
            print(f"  Page {pno}/{total_pages}: {len(sw_posts)} Switch posts (chunk total: {len(found)})", flush=True)
            if pno >= total_pages:
                break
            time.sleep(0.25)
        return found, total_pages, last_ok

    top_count = min(3, max(1, max_pages)) if not crawl_all else 3
    top_posts, total_pages, _ = scan_wp_pages(list(range(1, top_count + 1)))
    total_added = 0
    rem_budget = 0 if crawl_all else max_posts
    if top_posts:
        got = process_posts(top_posts, rem_budget)
        total_added += got
        if not crawl_all:
            rem_budget = max(0, rem_budget - got)
        save_switch(cursor_next, total_pages)

    if total_pages >= 4 and (crawl_all or (max_pages > top_count and rem_budget > 0)):
        start_pg = 4 if crawl_all else cursor_next
        if start_pg > total_pages:
            start_pg = 4
        end_limit = total_pages if crawl_all else min(total_pages, start_pg + (max_pages - top_count) - 1)
        cur_pg = start_pg
        while cur_pg <= end_limit:
            chunk_end = min(end_limit, cur_pg + max(1, chunk_pages) - 1)
            print(f"\n  --- Switch Chunk: pages {cur_pg}..{chunk_end} / {total_pages} ---", flush=True)
            chunk_posts, tp2, last_ok = scan_wp_pages(list(range(cur_pg, chunk_end + 1)))
            if tp2 > total_pages:
                total_pages = tp2
                if crawl_all:
                    end_limit = total_pages
            next_after = (last_ok + 1) if last_ok >= cur_pg else cur_pg
            if next_after > total_pages:
                next_after = 4
            if chunk_posts:
                got = process_posts(chunk_posts, rem_budget)
                total_added += got
                if not crawl_all:
                    rem_budget = max(0, rem_budget - got)
            cursor_next = next_after
            total_saved = save_switch(cursor_next, total_pages)
            print(f"  [CHECKPOINT] Saved {total_saved} Switch titles (nextPage={cursor_next}/{total_pages})", flush=True)
            if last_ok < cur_pg:
                break
            cur_pg = last_ok + 1
            if not crawl_all and rem_budget <= 0:
                break
            if cur_pg <= end_limit:
                time.sleep(3.0)

    total_saved = save_switch(cursor_next, total_pages)
    print(f"  [OK] Wrote {dst} ({total_saved} titles, +{total_added} merged/added, nextPage={cursor_next}/{total_pages})", flush=True)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--dlps-max-pages", type=int, default=15)
    ap.add_argument("--dlps-max-games", type=int, default=150)
    ap.add_argument("--dlps-all", action="store_true", help="Crawl all DLPSGame PS5 pages in polite chunks")
    ap.add_argument("--dlps-chunk-pages", type=int, default=10)
    ap.add_argument("--switch-max-pages", type=int, default=40)
    ap.add_argument("--switch-max-posts", type=int, default=300)
    ap.add_argument("--switch-all", action="store_true", help="Crawl all Switch pages in chunks")
    ap.add_argument("--switch-chunk-pages", type=int, default=20)
    ap.add_argument("--skip-dlps", action="store_true")
    ap.add_argument("--skip-switch", action="store_true")
    args = ap.parse_args()

    if not args.skip_dlps:
        sync_dlps(args.dlps_max_pages, args.dlps_max_games, crawl_all=args.dlps_all, chunk_pages=args.dlps_chunk_pages)
    if not args.skip_switch:
        sync_switch(args.switch_max_pages, args.switch_max_posts, crawl_all=args.switch_all, chunk_pages=args.switch_chunk_pages)


if __name__ == "__main__":
    main()
