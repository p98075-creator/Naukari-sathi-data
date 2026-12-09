#!/usr/bin/env python3
"""Naukri Saathi notice robot.

Checks official government websites, finds NEW notices (jobs, admit cards,
exam city, results, answer keys, scholarships, exam dates) and writes them
to data/data.json for the app. Pure Python standard library, no installs.
"""
import hashlib
import json
import re
import ssl
import sys
import time
import urllib.request
import urllib.error
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urljoin, urlparse

ROOT = Path(__file__).resolve().parent.parent
SOURCES_FILE = ROOT / "sources.json"
DATA_FILE = ROOT / "data" / "data.json"
STATUS_FILE = ROOT / "data" / "status.json"

MAX_ITEMS = 800            # keep the newest N items
KEEP_DAYS = 90             # drop items older than this
TIMEOUT = 15
WORKERS = 8
UA = ("Mozilla/5.0 (Linux; Android 13; Pixel 7) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/124.0 Mobile Safari/537.36")

# ---- classification: first match wins, order matters -----------------------
CATEGORIES = [
    ("exam_city", [r"exam(ination)?\s*city", r"city\s*(intimation|slip|allotment|information)",
                   r"city\s*of\s*(the\s*)?exam", r"परीक्षा\s*शहर", r"सिटी\s*स्लिप"]),
    ("admit_card", [r"admit\s*card", r"e-?\s*admit", r"hall\s*ticket", r"call\s*letter",
                    r"प्रवेश\s*पत्र", r"एडमिट\s*कार्ड", r"download\s*(your\s*)?(e-)?card"]),
    ("answer_key", [r"answer\s*key", r"response\s*sheet", r"objection", r"provisional\s*key",
                    r"उत्तर\s*कुंजी", r"आंसर\s*की"]),
    ("result", [r"\bresults?\b", r"merit\s*list", r"cut-?\s*off", r"score\s*card", r"scorecard",
                r"selected\s*candidates", r"final\s*(list|selection)", r"provisional\s*list",
                r"परिणाम", r"रिजल्ट", r"मेरिट"]),
    ("scholarship", [r"scholarship", r"fellowship", r"छात्रवृत्ति", r"स्कॉलरशिप"]),
    ("exam_date", [r"exam(ination)?\s*(date|schedule|calendar)", r"date\s*sheet", r"time\s*table",
                   r"tentative\s*(date|schedule)", r"postpone", r"rescheduled?", r"revised\s*(date|schedule)",
                   r"परीक्षा\s*(तिथि|कार्यक्रम)", r"annual\s*calendar", r"schedule\s*of"]),
    ("job", [r"recruitment", r"vacanc", r"notification", r"advertisement", r"advt", r"apply\s*online",
             r"online\s*application", r"\bposts?\b", r"engagement", r"walk-?in", r"bharti", r"agniveer",
             r"examination[, ]", r"\bexam\b", r"भर्ती", r"विज्ञापन", r"रिक्त", r"आवेदन", r"अधिसूचना"]),
]
CATEGORY_RES = [(c, [re.compile(p, re.I) for p in pats]) for c, pats in CATEGORIES]

# links that are never real notices
JUNK = re.compile(
    r"^(home|about|contact|sitemap|site map|login|log in|register|sign in|skip to|"
    r"screen reader|feedback|faq|help|privacy|disclaimer|terms|hyperlink policy|"
    r"read more|click here|more|view all|archive|back|next|previous|top|"
    r"facebook|twitter|instagram|youtube|linkedin|whatsapp|telegram|"
    r"main content|text size|a\+|a-|a|hindi|english|दिव्यांग)$", re.I)
SKIP_SCHEMES = ("javascript:", "mailto:", "tel:", "#", "whatsapp:", "sms:")
SKIP_EXT = (".jpg", ".jpeg", ".png", ".gif", ".svg", ".ico", ".css", ".js", ".mp4", ".webp")


def classify(title):
    for cat, regs in CATEGORY_RES:
        for rg in regs:
            if rg.search(title):
                return cat
    return None


# ---- html link extraction ---------------------------------------------------
class LinkParser(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.links = []          # (href, text)
        self._href = None
        self._buf = []
        self._skip = 0

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style", "noscript"):
            self._skip += 1
        if tag == "a":
            self._href = dict(attrs).get("href")
            self._buf = []
            title = dict(attrs).get("title")
            if title:
                self._title = title
            else:
                self._title = None

    def handle_endtag(self, tag):
        if tag in ("script", "style", "noscript") and self._skip:
            self._skip -= 1
        if tag == "a" and self._href is not None:
            text = " ".join("".join(self._buf).split())
            if len(text) < 6 and getattr(self, "_title", None):
                text = " ".join(self._title.split())
            self.links.append((self._href, text))
            self._href = None
            self._buf = []

    def handle_data(self, data):
        if self._href is not None and not self._skip:
            self._buf.append(data)


def parse_rss(text):
    items = []
    for m in re.finditer(r"<(item|entry)\b.*?</\1>", text, re.S | re.I):
        blk = m.group(0)
        t = re.search(r"<title[^>]*>(.*?)</title>", blk, re.S | re.I)
        l = re.search(r"<link[^>]*>(.*?)</link>", blk, re.S | re.I) or \
            re.search(r"<link[^>]*href=[\"']([^\"']+)", blk, re.I)
        if t and l:
            clean = lambda s: re.sub(r"<!\[CDATA\[|\]\]>", "", s).strip()
            items.append((clean(l.group(1)), clean(t.group(1))))
    return items


def parse_html(text, base):
    p = LinkParser()
    try:
        p.feed(text)
    except Exception:
        pass
    return p.links


# ---- networking -------------------------------------------------------------
def fetch(url):
    """Return (text, note). Verified TLS first; many .gov.in sites have broken
    certificates, so retry once without verification (public data only)."""
    headers = {"User-Agent": UA, "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
               "Accept-Language": "en-IN,en;q=0.9,hi;q=0.8"}
    last = None
    for attempt, verify in enumerate((True, True, False)):
        try:
            ctx = ssl.create_default_context()
            if not verify:
                ctx.check_hostname = False
                ctx.verify_mode = ssl.CERT_NONE
                # many old government servers need legacy TLS renegotiation
                ctx.options |= getattr(ssl, "OP_LEGACY_SERVER_CONNECT", 0x4)
            req = urllib.request.Request(url, headers=headers)
            with urllib.request.urlopen(req, timeout=TIMEOUT, context=ctx) as r:
                raw = r.read(3_000_000)
                enc = r.headers.get_content_charset() or "utf-8"
            return raw.decode(enc, errors="replace"), ("ssl-fallback" if not verify else "")
        except urllib.error.HTTPError as e:
            last = f"HTTP {e.code}"
            if e.code in (403, 429, 503):
                time.sleep(2)
        except ssl.SSLError as e:
            last = f"SSL {e.__class__.__name__}"
        except Exception as e:
            last = f"{e.__class__.__name__}: {str(e)[:80]}"
            if attempt == 1 and "SSL" not in last and "certificate" not in last.lower():
                break
    raise RuntimeError(last or "unknown error")


UI_JUNK = re.compile(r"(open_in_new|new_window|opens? in (a )?new (window|tab)|\(opens[^)]*\))", re.I)


def valid(title, cat):
    """Reject website menu labels that only look like notices."""
    words = len(title.split())
    has_digit = bool(re.search(r"\d", title))
    if words < 4 and not has_digit:
        return False
    if cat == "job" and not (has_digit or words >= 7):
        return False
    return True


YEAR_RE = re.compile(r"(?<!\d)(20\d\d)(?!\d)")
CLICK_JUNK = re.compile(r"\s*(हेतु\s*)?क्लिक\s*करें\s*$|\s*click\s*here\s*(to\s*\w+)?\s*$", re.I)


def is_recent(title, url, year):
    """Drop old archive notices: newest year mentioned must be this or last year."""
    years = [int(y) for y in YEAR_RE.findall(title + " " + url)]
    return (not years) or max(years) >= year - 1


def dedupe_by_url(items):
    """Same link with several titles (menu text + clean text): keep the shortest."""
    best = {}
    for it in items:
        key = (it["source"], it["url"].split("#")[0].rstrip("/"))
        if key not in best or len(it["title"]) < len(best[key]["title"]):
            best[key] = it
    return list(best.values())


def norm_title(t):
    t = UI_JUNK.sub(" ", t)
    t = re.sub(r"\s+", " ", t).strip(" -–|:•·\u00a0")
    t = re.sub(r"\b(new|latest)\b\s*$", "", t, flags=re.I).strip(" -–|:•·")
    t = CLICK_JUNK.sub("", t).strip(" -–|:•·")
    return t


def make_id(source_id, url, title):
    key = f"{source_id}|{url.split('#')[0].rstrip('/')}|{title.lower()[:80]}"
    return hashlib.sha1(key.encode("utf-8")).hexdigest()[:16]


def scrape(src):
    """Return (items, note) for one source."""
    text, note = fetch(src["url"])
    if src.get("type") == "rss" or text.lstrip()[:200].lower().find("<rss") >= 0:
        pairs = parse_rss(text)
    else:
        pairs = [(h, t) for h, t in parse_html(text, src["url"])]
    out, seen = [], set()
    for href, title in pairs:
        if not href or href.strip().lower().startswith(SKIP_SCHEMES):
            continue
        url = urljoin(src["url"], href.strip())
        if urlparse(url).scheme not in ("http", "https"):
            continue
        if urlparse(url).path.lower().endswith(SKIP_EXT):
            continue
        title = norm_title(title)
        if len(title) < 12 or len(title) > 300 or JUNK.match(title):
            continue
        cat = classify(title)
        if not cat or not valid(title, cat):
            continue
        if not is_recent(title, url, datetime.now(timezone.utc).year):
            continue
        iid = make_id(src["id"], url, title)
        if iid in seen:
            continue
        seen.add(iid)
        out.append({"id": iid, "title": title, "url": url, "source": src["id"],
                    "source_name": src["name"], "group": src["group"], "category": cat})
    return dedupe_by_url(out), note


def main():
    now = datetime.now(timezone.utc)
    now_s = now.strftime("%Y-%m-%dT%H:%M:%SZ")
    sources = json.loads(SOURCES_FILE.read_text(encoding="utf-8"))["sources"]

    old = {"items": [], "seen_sources": []}
    if DATA_FILE.exists():
        try:
            old = json.loads(DATA_FILE.read_text(encoding="utf-8"))
        except Exception:
            pass
    old_status = {}
    if STATUS_FILE.exists():
        try:
            old_status = json.loads(STATUS_FILE.read_text(encoding="utf-8")).get("sources", {})
        except Exception:
            pass

    year = now.year
    kept = [i for i in old.get("items", [])
            if valid(i["title"], i["category"]) and is_recent(i["title"], i["url"], year)]
    known = {i["id"]: i for i in dedupe_by_url(kept)}
    seen_sources = set(old.get("seen_sources", []))

    def run(src):
        try:
            items, note = scrape(src)
            return src, items, note, None
        except Exception as e:
            return src, [], "", str(e)

    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        results = list(ex.map(run, sources))

    new_count = 0
    status = {}
    for src, items, note, err in results:
        prev = old_status.get(src["id"], {})
        if err:
            status[src["id"]] = {"name": src["name"], "ok": False, "error": err,
                                 "fails": prev.get("fails", 0) + 1,
                                 "last_ok": prev.get("last_ok"), "found": 0}
            continue
        first_time = src["id"] not in seen_sources
        seen_sources.add(src["id"])
        fresh = 0
        for it in items:
            if it["id"] in known:
                continue
            it["first_seen"] = now_s
            # first ever fetch of a source = baseline: show it but don't notify
            it["seeded"] = bool(first_time)
            known[it["id"]] = it
            fresh += 1
            if not first_time:
                new_count += 1
        status[src["id"]] = {"name": src["name"], "ok": True, "error": "", "fails": 0,
                             "last_ok": now_s, "found": len(items), "new": fresh,
                             "note": note}

    # prune + sort
    cutoff = (now - timedelta(days=KEEP_DAYS)).strftime("%Y-%m-%dT%H:%M:%SZ")
    items = [i for i in known.values() if i["first_seen"] >= cutoff]
    items.sort(key=lambda i: (i["first_seen"], i["id"]), reverse=True)
    items = items[:MAX_ITEMS]

    changed_items = [i["id"] for i in items] != [i["id"] for i in old.get("items", [])]
    data = {"schema": 1,
            "generated_at": now_s if changed_items else old.get("generated_at", now_s),
            "categories": ["job", "admit_card", "exam_city", "result", "answer_key",
                           "scholarship", "exam_date"],
            "seen_sources": sorted(seen_sources),
            "items": items}

    ok = sum(1 for s in status.values() if s["ok"])
    old_ok = {k: v.get("ok") for k, v in old_status.items()}
    new_ok = {k: v["ok"] for k, v in status.items()}
    status_doc = {"checked_at": now_s, "sources_ok": ok, "sources_total": len(status),
                  "sources": status}
    # avoid a commit every 15 minutes: refresh status only if health changed or >12h old
    write_status = (old_ok != new_ok) or not STATUS_FILE.exists()
    if not write_status:
        try:
            last = datetime.strptime(json.loads(STATUS_FILE.read_text())["checked_at"],
                                     "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
            write_status = (now - last) > timedelta(hours=12)
        except Exception:
            write_status = True

    DATA_FILE.parent.mkdir(parents=True, exist_ok=True)
    if changed_items or not DATA_FILE.exists():
        DATA_FILE.write_text(json.dumps(data, ensure_ascii=False, indent=1), encoding="utf-8")
    if write_status:
        STATUS_FILE.write_text(json.dumps(status_doc, ensure_ascii=False, indent=1), encoding="utf-8")

    print(f"sources ok: {ok}/{len(status)} | new items: {new_count} | total kept: {len(items)}")
    for sid, s in status.items():
        if not s["ok"]:
            print(f"  FAIL {sid}: {s['error']}")
    if ok == 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
      
