#!/usr/bin/env python3
"""
KUPON-2049 // Gunluk 2 Kupon Analiz Botu (v6 - 429 Hiz Limiti Cozumu + Canli Iddaa/Nesine Oranlari)
Duzeltmeler:
- API-Football Ucretsiz Plan Dakika Limiti (10 istek/dk) Korumasi:
  Eski kod 0.18 sn arayla istek attigi icin 10. istekten sonra `429 Too Many Requests` aliyordu.
  Artik kayan pencere (sliding window: 62 saniyede en fazla 9 istek) + otomatik 429 yeniden deneme var.
- Canli Yasal Iddaa / Nesine Oran Cekici (0 API-Football kredisi!):
  GitHub sunucusundan HTTP 200 donen `iddaa.com` ve `nesine.com` resmi bultenlerini ceker,
  takim adi + mac saati ile birebir eslestirip gercek yasal oranlari kullanir.
  Eger bir mac Iddaa bulteninde eslesmezse API-Football /odds + yasal marj kalibrasyonuna (x0.91) duser.
- 2 Ayri Kupon (3 Saglam + 3 Firsat = 6 benzersiz mac; yarin 4+4 icin asagidaki iki sayiyi 4 yap).
"""

import os
import re
import sys
import json
import math
import time
import hashlib
import statistics
import unicodedata
from difflib import SequenceMatcher
from collections import defaultdict, deque
from datetime import datetime, timezone, timedelta
import requests

API_BASE = "https://v3.football.api-sports.io"
TR_TZ = timezone(timedelta(hours=3))

# =============================================================================
# KUPON BOYUTLARI (Yarin 4+4'e cikarmak icin bu iki sayiyi 4 yapman yeterli!)
# =============================================================================
SAFE_COUPON_SIZE = 3
VALUE_COUPON_SIZE = 3

# Genisletilmis 47 Liglik Kaliteli Havuz (Hem gollu hem kapali/dusuk skorlu ligler)
PRIORITY_LEAGUES = {
    203: 100,  # Turkiye Super Lig
    204: 88,   # Turkiye 1. Lig
    206: 90,   # Turkiye Kupasi
    2: 99,     # UEFA Champions League
    3: 98,     # UEFA Europa League
    848: 96,   # UEFA Conference League
    39: 96,    # Premier League
    140: 96,   # La Liga
    135: 96,   # Serie A
    78: 96,    # Bundesliga
    61: 94,    # Ligue 1
    88: 92,    # Eredivisie
    94: 90,    # Liga Portugal
    144: 90,   # Belgian Pro League
    179: 87,   # Scottish Premiership
    218: 88,   # Austrian Bundesliga
    207: 88,   # Swiss Super League
    119: 86,   # Danish Superliga
    103: 86,   # Norwegian Eliteserien
    113: 85,   # Swedish Allsvenskan
    106: 84,   # Polish Ekstraklasa
    345: 84,   # Czech First League
    197: 85,   # Super League Greece
    210: 83,   # Croatia HNL
    283: 82,   # Romania Liga I
    286: 82,   # Serbia Super Liga
    40: 89,    # England Championship
    41: 84,    # England League One
    79: 89,    # Germany 2. Bundesliga
    136: 87,   # Italy Serie B
    141: 87,   # Spain La Liga 2
    62: 86,    # France Ligue 2
    89: 87,    # Netherlands Eerste Divisie
    45: 88,    # FA Cup
    48: 86,    # EFL Cup
    143: 87,   # Copa del Rey
    137: 87,   # Coppa Italia
    81: 88,    # DFB Pokal
    66: 85,    # Coupe de France
    71: 86,    # Brasileirao Serie A
    128: 87,   # Argentina Liga Profesional
    253: 86,   # USA MLS
    262: 85,   # Mexico Liga MX
    188: 86,   # Australia A-League
    98: 83,    # Japan J1 League
    292: 82,   # South Korea K-League 1
    13: 88,    # Copa Libertadores
}

PREFERRED_BOOKMAKERS = {8, 4, 6, 11, 1, 2, 3, 16, 32}

# Tarama ve Oran Sinirlari
DEFAULT_MAX_CANDIDATES = 40    # Tam 100 kotada en fazla 40 mac taranir (~5 dk toplam sure)
MAX_PER_LEAGUE_SCAN = 3
DEFAULT_MAX_ODDS_CHECK = 14
MAX_PER_LEAGUE_PICK = 2

# Yasal Bahis (Iddaa) Marj Kalibrasyonu (sadece canli Iddaa'da eslesmeyen maclarin yedegi)
IDDAA_GLOBAL_MULTIPLIER = 0.91
IDDAA_MODEL_PAYOUT = 0.86

# Saglam Kupon Oran Bandi (Yasal Iddaa olceginde)
SAFE_MIN_ODDS = 1.12
SAFE_MAX_ODDS = 1.48
SAFE_SWEET_MIN = 1.18
SAFE_SWEET_MAX = 1.40

# Firsat Kuponu Oran Bandi (Yasal Iddaa olceginde)
VALUE_MIN_ODDS = 1.48
VALUE_MAX_ODDS = 2.40
VALUE_SWEET_MIN = 1.58
VALUE_SWEET_MAX = 2.10

# API-Football Kayan Pencere Hiz Limiti (10 istek/dakika -> guvenli 9 istek / 63 sn)
MAX_REQ_PER_WINDOW = 9
RATE_WINDOW_SEC = 63.0
_API_REQ_TIMESTAMPS = deque()

API_QUOTA = {
    "remaining": None,
    "limit": 100,
    "used_this_run": 0,
}


def safe_float(val, default=0.0):
    if val is None:
        return default
    if isinstance(val, (int, float)):
        return float(val)
    s = str(val).strip().replace("%", "").replace(",", ".")
    try:
        return float(s)
    except ValueError:
        return default


def already_refreshed_this_morning(out_path, today_iso):
    """Yedek cron (10:47) calistiginda 10:17 zaten basardiysa bosuna API harcamaz."""
    if not os.path.exists(out_path):
        return False
    try:
        with open(out_path, "r", encoding="utf-8") as f:
            prev = json.load(f)
        if prev.get("date") != today_iso or not prev.get("picks"):
            return False
        upd = str(prev.get("updated_at") or "").strip()
        if " " in upd:
            hhmm = upd.split(" ")[-1]
            hh, mm = [int(x) for x in hhmm.split(":")[:2]]
            if hh > 9 or (hh == 9 and mm >= 30):
                return True
    except Exception:
        return False
    return False


def _wait_for_rate_slot():
    """API-Football ucretsiz planin 10 istek/dk sinirina takilmamak icin otomatik bekler."""
    now = time.monotonic()
    while _API_REQ_TIMESTAMPS and (now - _API_REQ_TIMESTAMPS[0]) >= RATE_WINDOW_SEC:
        _API_REQ_TIMESTAMPS.popleft()
    if len(_API_REQ_TIMESTAMPS) >= MAX_REQ_PER_WINDOW:
        wait_s = RATE_WINDOW_SEC - (now - _API_REQ_TIMESTAMPS[0]) + 0.5
        if wait_s > 0:
            print(f"[HIZ LIMITI] Dakikalik API limitini korumak icin {wait_s:.1f} sn bekleniyor...")
            time.sleep(wait_s)
        now = time.monotonic()
        while _API_REQ_TIMESTAMPS and (now - _API_REQ_TIMESTAMPS[0]) >= RATE_WINDOW_SEC:
            _API_REQ_TIMESTAMPS.popleft()
    _API_REQ_TIMESTAMPS.append(time.monotonic())


def api_get(endpoint, params, api_key, retries=1):
    headers = {"x-apisports-key": api_key}
    url = f"{API_BASE}{endpoint}"

    for attempt in range(retries + 1):
        _wait_for_rate_slot()
        try:
            resp = requests.get(url, headers=headers, params=params, timeout=20)
            rem_hdr = resp.headers.get("x-ratelimit-requests-remaining") or resp.headers.get("X-RateLimit-Requests-Remaining")
            lim_hdr = resp.headers.get("x-ratelimit-requests-limit") or resp.headers.get("X-RateLimit-Requests-Limit")
            if rem_hdr is not None:
                try:
                    API_QUOTA["remaining"] = int(rem_hdr)
                except ValueError:
                    pass
            if lim_hdr is not None:
                try:
                    API_QUOTA["limit"] = int(lim_hdr)
                except ValueError:
                    pass

            if resp.status_code == 429:
                if attempt < retries:
                    print(f"[429 BEKLEME] {endpoint} dakika limitine takildi, 63 sn bekleyip tekrar deneniyor...")
                    _API_REQ_TIMESTAMPS.clear()
                    time.sleep(63.0)
                    continue
                print(f"[API HATA] {endpoint} -> 429 Too Many Requests (tekrar denemede de limit dolu)", file=sys.stderr)
                return []

            API_QUOTA["used_this_run"] += 1
            resp.raise_for_status()
            data = resp.json()
            errors = data.get("errors")
            if errors and (isinstance(errors, dict) and len(errors) > 0 or isinstance(errors, list) and len(errors) > 0):
                err_txt = str(errors).lower()
                if "rate limit" in err_txt and attempt < retries:
                    print(f"[429 BEKLEME] API rateLimit uyarisi, 63 sn bekleniyor...")
                    _API_REQ_TIMESTAMPS.clear()
                    time.sleep(63.0)
                    continue
                print(f"[API UYARI] {endpoint} -> {errors}", file=sys.stderr)
                return []
            return data.get("response", [])
        except Exception as e:
            print(f"[API HATA] {endpoint} -> {e}", file=sys.stderr)
            return []
    return []


# =============================================================================
# CANLI YASAL IDDAA / NESINE ORAN MOTORU (0 API-FOOTBALL KREDISI!)
# =============================================================================
_TR_MAP = str.maketrans({
    "ç": "c", "Ç": "c", "ğ": "g", "Ğ": "g", "ı": "i", "İ": "i",
    "ö": "o", "Ö": "o", "ş": "s", "Ş": "s", "ü": "u", "Ü": "u",
})
_NOISE_WORDS = {
    "fc", "fk", "sk", "sc", "ac", "cf", "cd", "ud", "rc", "sv", "tsv", "vfb",
    "as", "ss", "us", "afc", "bk", "if", "ik", "club", "clube", "sport",
    "spor", "futbol", "football", "calcio", "de", "del", "la", "el", "los", "las",
}


def normalize_team_name(name):
    if not name:
        return ""
    s = str(name).translate(_TR_MAP)
    s = unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode("ascii").lower()
    s = re.sub(r"[^a-z0-9\s]", " ", s)
    tokens = [t for t in s.split() if t and t not in _NOISE_WORDS]
    if not tokens:
        tokens = s.split()
    return " ".join(tokens)


def team_similarity(name_a, name_b):
    na = normalize_team_name(name_a)
    nb = normalize_team_name(name_b)
    if not na or not nb:
        return 0.0
    if na == nb:
        return 1.0
    if na in nb or nb in na:
        return 0.88
    ta = set(na.split())
    tb = set(nb.split())
    if ta and tb:
        overlap = len(ta & tb) / max(len(ta), len(tb))
        if overlap >= 0.5:
            return max(0.76, overlap)
    return SequenceMatcher(None, na, nb).ratio()


def _parse_iddaa_events(events):
    """sportsbookv2.iddaa.com events listesini standart market sozlugune cevirir."""
    parsed = []
    logged_sample = False

    for ev in events:
        if not isinstance(ev, dict):
            continue
        hn = ev.get("hn") or ev.get("homeTeam") or ""
        an = ev.get("an") or ev.get("awayTeam") or ""
        if not hn or not an:
            continue
        ts = ev.get("d") or ev.get("date") or 0
        try:
            ts = int(ts)
            if ts > 10**12:  # milisaniye ise saniyeye cevir
                ts = ts // 1000
        except Exception:
            ts = 0

        markets_raw = ev.get("m") or ev.get("markets") or []
        if not logged_sample and markets_raw:
            sample_m = []
            for m in markets_raw[:12]:
                outs = [(o.get("no"), o.get("n"), o.get("odd") or o.get("o")) for o in (m.get("o") or [])[:4]]
                sample_m.append({"t": m.get("t"), "st": m.get("st"), "sov": m.get("sov"), "o": outs})
            print(f"[IDDAA ORNEK] {hn} - {an} | {json.dumps(sample_m, ensure_ascii=False)[:420]}")
            logged_sample = True

        odds = {}
        for m in markets_raw:
            if not isinstance(m, dict):
                continue
            mt = m.get("t")
            sov = str(m.get("sov") or "").replace(",", ".").strip()
            outs = m.get("o") or []
            if not outs:
                continue

            # Yardimci: cikti ismine veya sirasina gore oran al
            by_name = {}
            by_no = {}
            ordered_odds = []
            for idx_o, o in enumerate(outs, 1):
                ov = safe_float(o.get("odd") if o.get("odd") is not None else o.get("o"), 0.0)
                if ov < 1.01 or ov > 35.0:
                    continue
                oname = str(o.get("n") or "").strip().lower()
                ono = o.get("no") if o.get("no") is not None else idx_o
                if oname:
                    by_name[oname] = ov
                by_no[str(ono)] = ov
                ordered_odds.append((oname, ov))

            # 1) Mac Sonucu (t == 1)
            if mt == 1 and len(ordered_odds) == 3:
                o1 = by_name.get("1") or by_no.get("1") or ordered_odds[0][1]
                ox = by_name.get("0") or by_name.get("x") or by_no.get("2") or ordered_odds[1][1]
                o2 = by_name.get("2") or by_no.get("3") or ordered_odds[2][1]
                if o1 and ox and o2:
                    odds["ms1"], odds["msx"], odds["ms2"] = round(o1, 2), round(ox, 2), round(o2, 2)

            # 2) Cifte Sans (t == 2 veya cikti isimlerinde 1-0 / 0-2)
            elif (mt == 2 or ("1-0" in by_name and "0-2" in by_name)) and len(ordered_odds) == 3:
                o1x = by_name.get("1-0") or by_name.get("1x") or by_no.get("1") or ordered_odds[0][1]
                ox2 = by_name.get("0-2") or by_name.get("x2") or by_no.get("3") or ordered_odds[2][1]
                if o1x:
                    odds["dc1x"] = round(o1x, 2)
                if ox2:
                    odds["dcx2"] = round(ox2, 2)

            # 3) Karsilikli Gol (Var / Yok)
            elif len(ordered_odds) == 2 and (("var" in by_name and "yok" in by_name) or mt == 89):
                oy = by_name.get("var") or by_no.get("1") or ordered_odds[0][1]
                on = by_name.get("yok") or by_no.get("2") or ordered_odds[1][1]
                if oy:
                    odds["btts_yes"] = round(oy, 2)
                if on:
                    odds["btts_no"] = round(on, 2)

            # 4) Alt / Ust (1.5, 2.5, 3.5) -> sov degeri ve Alt/Ust isimleriyle guvenli eslesme
            elif len(ordered_odds) == 2 and ("alt" in by_name or "üst" in by_name or "ust" in by_name):
                o_alt = by_name.get("alt") or ordered_odds[0][1]
                o_ust = by_name.get("üst") or by_name.get("ust") or ordered_odds[1][1]
                # Sadece tam mac (iy / takim golu olmayan) 1.5, 2.5, 3.5 baremleri
                if sov in ("1.5", "1.50") and "over15" not in odds:
                    if o_ust:
                        odds["over15"] = round(o_ust, 2)
                elif sov in ("2.5", "2.50") and "over25" not in odds:
                    if o_alt:
                        odds["under25"] = round(o_alt, 2)
                    if o_ust:
                        odds["over25"] = round(o_ust, 2)
                elif sov in ("3.5", "3.50") and "under35" not in odds:
                    if o_alt:
                        odds["under35"] = round(o_alt, 2)

        # Cifte Sans eksikse gercek Iddaa MS 1-X-2 oranlarindan birebir turet (yasal marj korunur)
        if "ms1" in odds and "msx" in odds:
            derived_1x = round(max(1.02, (1.0 / ((1.0 / odds["ms1"]) + (1.0 / odds["msx"])))), 2)
            if "dc1x" not in odds or odds["dc1x"] >= odds["ms1"]:
                odds["dc1x"] = min(round(odds["ms1"] - 0.04, 2), derived_1x)
        if "ms2" in odds and "msx" in odds:
            derived_x2 = round(max(1.02, (1.0 / ((1.0 / odds["ms2"]) + (1.0 / odds["msx"])))), 2)
            if "dcx2" not in odds or odds["dcx2"] >= odds["ms2"]:
                odds["dcx2"] = min(round(odds["ms2"] - 0.04, 2), derived_x2)

        # Matematiksel tutarlilik kontrolu (Alt/Ust yanlis markete denk gelmesin)
        if "under35" in odds and "under25" in odds and odds["under35"] >= odds["under25"]:
            odds.pop("under35", None)
        if "over15" in odds and "over25" in odds and odds["over15"] >= odds["over25"]:
            odds.pop("over15", None)

        if odds:
            parsed.append({"home": hn, "away": an, "ts": ts, "odds": odds, "src": "iddaa"})

    return parsed


def _parse_nesine_events(sg_obj):
    """bulten.nesine.com sg.EA listesini standart market sozlugune cevirir."""
    parsed = []
    if not isinstance(sg_obj, dict):
        return parsed
    ea = sg_obj.get("EA") or []
    logged_sample = False

    for ev in ea:
        if not isinstance(ev, dict):
            continue
        # Sadece futbol (TYPE == 1 veya C/S kodu)
        if ev.get("TYPE") not in (1, "1", None):
            continue
        hn = ev.get("HN") or ""
        an = ev.get("AN") or ""
        if not hn or not an:
            continue

        ma = ev.get("MA") or []
        if not logged_sample and ma:
            sample_m = []
            for m in ma[:10]:
                outs = [(o.get("N"), o.get("O")) for o in (m.get("OCA") or [])[:4]]
                sample_m.append({"MTID": m.get("MTID"), "SOV": m.get("SOV"), "OCA": outs})
            print(f"[NESINE ORNEK] {hn} - {an} | {json.dumps(sample_m, ensure_ascii=False)[:420]}")
            logged_sample = True

        odds = {}
        for m in ma:
            if not isinstance(m, dict):
                continue
            mtid = m.get("MTID")
            sov = str(m.get("SOV") or "").replace(",", ".").strip()
            oca = m.get("OCA") or []
            vals = [safe_float(o.get("O"), 0.0) for o in oca]
            if not vals or any(v < 1.01 or v > 35.0 for v in vals):
                continue

            if mtid == 1 and len(vals) == 3:
                odds["ms1"], odds["msx"], odds["ms2"] = round(vals[0], 2), round(vals[1], 2), round(vals[2], 2)
            elif mtid == 2 and len(vals) == 3:
                odds["dc1x"], odds["dcx2"] = round(vals[0], 2), round(vals[2], 2)
            elif mtid == 89 and len(vals) == 2:
                odds["btts_yes"], odds["btts_no"] = round(vals[0], 2), round(vals[1], 2)
            elif mtid == 101 and len(vals) == 2:
                odds["under25"], odds["over25"] = round(vals[0], 2), round(vals[1], 2)
            elif mtid == 102 and len(vals) == 2:
                odds["over15"] = round(vals[1], 2)
            elif mtid == 103 and len(vals) == 2:
                odds["under35"] = round(vals[0], 2)
            elif len(vals) == 2 and sov in ("1.5", "2.5", "3.5"):
                if sov == "1.5" and "over15" not in odds:
                    odds["over15"] = round(vals[1], 2)
                elif sov == "2.5" and "over25" not in odds:
                    odds["under25"], odds["over25"] = round(vals[0], 2), round(vals[1], 2)
                elif sov == "3.5" and "under35" not in odds:
                    odds["under35"] = round(vals[0], 2)

        if "ms1" in odds and "msx" in odds:
            derived_1x = round(max(1.02, (1.0 / ((1.0 / odds["ms1"]) + (1.0 / odds["msx"])))), 2)
            if "dc1x" not in odds or odds["dc1x"] >= odds["ms1"]:
                odds["dc1x"] = min(round(odds["ms1"] - 0.04, 2), derived_1x)
        if "ms2" in odds and "msx" in odds:
            derived_x2 = round(max(1.02, (1.0 / ((1.0 / odds["ms2"]) + (1.0 / odds["msx"])))), 2)
            if "dcx2" not in odds or odds["dcx2"] >= odds["ms2"]:
                odds["dcx2"] = min(round(odds["ms2"] - 0.04, 2), derived_x2)

        if "under35" in odds and "under25" in odds and odds["under35"] >= odds["under25"]:
            odds.pop("under35", None)
        if "over15" in odds and "over25" in odds and odds["over15"] >= odds["over25"]:
            odds.pop("over15", None)

        if odds:
            parsed.append({"home": hn, "away": an, "ts": 0, "odds": odds, "src": "nesine"})

    return parsed


def fetch_turkish_legal_bulten():
    """
    Canli iddaa.com ve nesine.com bultenlerinden gercek yasal oranlari ceker (0 API-Football hakki!).
    """
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36",
        "Accept": "application/json, text/plain, */*",
        "Accept-Language": "tr-TR,tr;q=0.9",
    }
    combined = []

    # 1. iddaa.com
    try:
        r = requests.get("https://sportsbookv2.iddaa.com/sportsbook/events?st=1&type=0&version=0", headers=headers, timeout=12)
        if r.status_code == 200:
            js = r.json()
            data = js.get("data") or {}
            evs = data.get("events") if isinstance(data, dict) else (data if isinstance(data, list) else [])
            p_iddaa = _parse_iddaa_events(evs or [])
            combined.extend(p_iddaa)
            print(f"[CANLI IDDAA] {len(p_iddaa)} macin yasal orani cekildi.")
    except Exception as e:
        print(f"[CANLI IDDAA] Atlandi: {e}")

    # 2. nesine.com (ek/yedek bulten)
    try:
        r = requests.get("https://bulten.nesine.com/api/bulten/getprebultenfull", headers=headers, timeout=12)
        if r.status_code == 200:
            js = r.json()
            p_nesine = _parse_nesine_events(js.get("sg") or {})
            combined.extend(p_nesine)
            print(f"[CANLI NESINE] {len(p_nesine)} macin yasal orani cekildi.")
    except Exception as e:
        print(f"[CANLI NESINE] Atlandi: {e}")

    return combined


def lookup_legal_odds_for_match(home_name, away_name, kickoff_ts, legal_bulten):
    """API-Football macini canli Iddaa/Nesine bultenindeki gercek oranlarla eslestirir."""
    if not legal_bulten:
        return {}

    best_entry = None
    best_score = 0.0

    for item in legal_bulten:
        # Eger iki tarafta da timestamp varsa, 2 saatten fazla farkli maclari ele
        if kickoff_ts and item.get("ts"):
            if abs(kickoff_ts - item["ts"]) > 7200:
                continue
        sh = team_similarity(home_name, item["home"])
        if sh < 0.52:
            continue
        sa = team_similarity(away_name, item["away"])
        if sa < 0.52:
            continue
        avg_s = (sh + sa) / 2.0
        # Daha cok market iceren kayda hafif oncelik
        richness = min(0.05, len(item["odds"]) * 0.005)
        total_s = avg_s + richness
        if total_s > best_score and avg_s >= 0.62:
            best_score = total_s
            best_entry = item

    if best_entry:
        return dict(best_entry["odds"])
    return {}


def compute_dynamic_budget(remaining_after_fixtures, has_live_legal_odds=False):
    """
    Kalan gunluk API hakkinin durumuna gore kac mac taranacagini belirler.
    Canli Iddaa/Nesine oranlari geldiginde /odds icin neredeyse hic API-Football kredisi gerekmez!
    """
    total_target = SAFE_COUPON_SIZE + VALUE_COUPON_SIZE
    if remaining_after_fixtures is None:
        return 26, (4 if has_live_legal_odds else 10), True

    usable = max(0, remaining_after_fixtures - 5)

    if has_live_legal_odds:
        # Canli Iddaa oranlari aktif: sadece eslesmeyen olursa max 4 fallback /odds ayir
        if usable >= 50:
            return min(DEFAULT_MAX_CANDIDATES, usable - total_target - 4), 4, True
        elif usable >= 20:
            return max(10, usable - total_target - 2), 2, True
        elif usable >= 10:
            return max(6, usable - 2), 0, False
        else:
            return 0, 0, False
    else:
        if usable >= 65:
            odds_n = min(DEFAULT_MAX_ODDS_CHECK, max(12, total_target * 2 + 2))
            preds_n = min(DEFAULT_MAX_CANDIDATES, usable - odds_n - total_target)
            return preds_n, odds_n, True
        elif usable >= 32:
            odds_n = 10
            preds_n = max(12, min(28, usable - odds_n - total_target))
            return preds_n, odds_n, True
        elif usable >= 14:
            odds_n = 6
            preds_n = max(6, usable - odds_n)
            return preds_n, odds_n, False
        elif remaining_after_fixtures >= 8:
            return max(6, remaining_after_fixtures - 2), 0, False
        else:
            return 0, 0, False


def evaluate_pick_outcome(pick_key, hg, ag):
    tot = hg + ag
    if pick_key == "ms1":
        return hg > ag
    if pick_key == "ms2":
        return ag > hg
    if pick_key == "dc1x":
        return hg >= ag
    if pick_key == "dcx2":
        return ag >= hg
    if pick_key == "over15":
        return tot >= 2
    if pick_key == "over25":
        return tot >= 3
    if pick_key == "under25":
        return tot <= 2
    if pick_key == "under35":
        return tot <= 3
    if pick_key == "btts_yes":
        return hg >= 1 and ag >= 1
    if pick_key == "btts_no":
        return hg == 0 or ag == 0
    return None


def update_yesterday_scorecard(out_path, karne_path, today_iso, api_key):
    history = []
    if os.path.exists(karne_path):
        try:
            with open(karne_path, "r", encoding="utf-8") as f:
                history = json.load(f)
            if not isinstance(history, list):
                history = []
        except Exception:
            history = []

    graded_dates = {entry.get("date") for entry in history}

    if os.path.exists(out_path):
        try:
            with open(out_path, "r", encoding="utf-8") as f:
                prev = json.load(f)
            prev_date = prev.get("date")
            prev_picks = prev.get("picks") or []
            if prev_date and prev_date < today_iso and prev_date not in graded_dates and prev_picks:
                if API_QUOTA["remaining"] is None or API_QUOTA["remaining"] > 15:
                    ids = [str(p["fixture_id"]) for p in prev_picks if p.get("fixture_id")][:20]
                    if ids:
                        fx_list = api_get("/fixtures", {"ids": "-".join(ids)}, api_key)
                        score_map = {}
                        for fx in fx_list:
                            fid = (fx.get("fixture") or {}).get("id")
                            st = ((fx.get("fixture") or {}).get("status") or {}).get("short")
                            goals = fx.get("goals") or {}
                            if fid and st in ("FT", "AET", "PEN") and isinstance(goals.get("home"), int) and isinstance(goals.get("away"), int):
                                score_map[fid] = (goals["home"], goals["away"])

                        if score_map:
                            day_record = {
                                "date": prev_date,
                                "safe_won": 0, "safe_total": 0,
                                "value_won": 0, "value_total": 0,
                                "matches": []
                            }
                            for p in prev_picks:
                                fid = p.get("fixture_id")
                                if fid not in score_map:
                                    continue
                                hg, ag = score_map[fid]
                                won = evaluate_pick_outcome(p.get("pick_key"), hg, ag)
                                if won is None:
                                    continue
                                grp = p.get("coupon_type") or ("safe" if p.get("risk") == "Düşük Risk" else "value")
                                if grp == "safe":
                                    day_record["safe_total"] += 1
                                    if won:
                                        day_record["safe_won"] += 1
                                else:
                                    day_record["value_total"] += 1
                                    if won:
                                        day_record["value_won"] += 1
                                day_record["matches"].append({
                                    "match": f"{p.get('home')} - {p.get('away')}",
                                    "pick": p.get("pick"),
                                    "score": f"{hg}-{ag}",
                                    "coupon": grp,
                                    "won": won
                                })
                            if day_record["safe_total"] + day_record["value_total"] > 0:
                                history.append(day_record)
                                history = history[-14:]
                                os.makedirs(os.path.dirname(karne_path), exist_ok=True)
                                with open(karne_path, "w", encoding="utf-8") as f:
                                    json.dump(history, f, ensure_ascii=False, indent=2)
                                print(f"[KARNE] {prev_date} sonuclari islendi: Saglam {day_record['safe_won']}/{day_record['safe_total']} | Firsat {day_record['value_won']}/{day_record['value_total']}")
        except Exception as e:
            print(f"[BILGI] Karne guncelleme atlandi: {e}")

    if not history:
        return None

    recent7 = history[-7:]
    sw = sum(d.get("safe_won", 0) for d in recent7)
    st = sum(d.get("safe_total", 0) for d in recent7)
    vw = sum(d.get("value_won", 0) for d in recent7)
    vt = sum(d.get("value_total", 0) for d in recent7)
    last_day = recent7[-1]

    return {
        "days": len(recent7),
        "safe_won": sw,
        "safe_total": st,
        "value_won": vw,
        "value_total": vt,
        "last_date": last_day.get("date"),
        "last_safe": f"{last_day.get('safe_won', 0)}/{last_day.get('safe_total', 0)}",
        "last_value": f"{last_day.get('value_won', 0)}/{last_day.get('value_total', 0)}",
    }


def select_diverse_candidates(upcoming, today_iso, max_total=DEFAULT_MAX_CANDIDATES, max_per_league=MAX_PER_LEAGUE_SCAN):
    by_league = defaultdict(list)
    for fx in upcoming:
        lid = (fx.get("league") or {}).get("id")
        if lid in PRIORITY_LEAGUES:
            by_league[lid].append(fx)

    def match_sort_key(fx):
        fid = (fx.get("fixture") or {}).get("id") or 0
        iso = (fx.get("fixture") or {}).get("date") or ""
        prime_rank = 1
        try:
            dt = datetime.fromisoformat(iso.replace("Z", "+00:00")).astimezone(TR_TZ)
            if 14 <= dt.hour <= 23:
                prime_rank = 0
        except Exception:
            pass
        h = int(hashlib.md5(f"{today_iso}:{fid}".encode()).hexdigest()[:8], 16)
        return (prime_rank, h)

    for lid in by_league:
        by_league[lid].sort(key=match_sort_key)

    sorted_league_ids = sorted(by_league.keys(), key=lambda lid: PRIORITY_LEAGUES.get(lid, 0), reverse=True)

    selected = []
    selected_ids = set()

    for round_idx in range(max_per_league):
        for lid in sorted_league_ids:
            if len(selected) >= max_total:
                break
            league_matches = by_league[lid]
            if round_idx < len(league_matches):
                fx = league_matches[round_idx]
                fid = (fx.get("fixture") or {}).get("id")
                if fid and fid not in selected_ids:
                    selected.append(fx)
                    selected_ids.add(fid)
        if len(selected) >= max_total:
            break

    if len(selected) < max_total:
        for lid in sorted_league_ids:
            for fx in by_league[lid]:
                if len(selected) >= max_total:
                    break
                fid = (fx.get("fixture") or {}).get("id")
                if fid and fid not in selected_ids:
                    selected.append(fx)
                    selected_ids.add(fid)

    return selected


def poisson_pmf(lam, k):
    if lam <= 0:
        return 1.0 if k == 0 else 0.0
    return (math.exp(-lam) * (lam ** k)) / math.factorial(k)


def compute_poisson_markets(lam_home, lam_away, max_goals=6):
    lam_h = max(0.25, min(3.8, lam_home))
    lam_a = max(0.20, min(3.6, lam_away))

    p_home = p_draw = p_away = p_over15 = p_over25 = p_under35 = p_btts = 0.0
    for hg in range(max_goals + 1):
        ph = poisson_pmf(lam_h, hg)
        for ag in range(max_goals + 1):
            pa = poisson_pmf(lam_a, ag)
            p = ph * pa
            if hg > ag:
                p_home += p
            elif hg == ag:
                p_draw += p
            else:
                p_away += p
            if hg + ag >= 2:
                p_over15 += p
            if hg + ag >= 3:
                p_over25 += p
            if hg + ag <= 3:
                p_under35 += p
            if hg >= 1 and ag >= 1:
                p_btts += p

    total = p_home + p_draw + p_away
    if total > 0:
        p_home /= total
        p_draw /= total
        p_away /= total

    return {
        "ms1": p_home,
        "msx": p_draw,
        "ms2": p_away,
        "dc1x": p_home + p_draw,
        "dcx2": p_draw + p_away,
        "over15": p_over15,
        "over25": p_over25,
        "under25": max(0.0, 1.0 - p_over25),
        "under35": p_under35,
        "btts_yes": p_btts,
        "btts_no": max(0.0, 1.0 - p_btts),
    }


def translate_form(form_str):
    if not form_str:
        return []
    mp = {"W": "G", "D": "B", "L": "M"}
    chars = [mp[c] for c in str(form_str).upper() if c in mp]
    return chars[-5:]


def to_iddaa_odds(global_odd):
    o = safe_float(global_odd, 0.0)
    if o <= 1.01:
        return 1.02
    calibrated = round(o * IDDAA_GLOBAL_MULTIPLIER, 2)
    return max(1.02, min(round(o - 0.02, 2), calibrated))


def estimate_fair_odd(prob):
    return round(max(1.03, (1.0 / max(0.12, prob)) * IDDAA_MODEL_PAYOUT), 2)


def evaluate_fixture_dual_coupons(fixture, pred_payload):
    fx = fixture.get("fixture", {})
    lg = fixture.get("league", {})
    tm = fixture.get("teams", {})

    home_name = tm.get("home", {}).get("name", "Ev Sahibi")
    away_name = tm.get("away", {}).get("name", "Deplasman")
    league_id = lg.get("id")
    league_name = lg.get("name", "Lig")
    country = lg.get("country", "")
    kickoff_iso = fx.get("date", "")
    kickoff_ts = fx.get("timestamp") or 0
    kickoff_time = "--:--"
    try:
        dt = datetime.fromisoformat(kickoff_iso.replace("Z", "+00:00")).astimezone(TR_TZ)
        kickoff_time = dt.strftime("%H:%M")
        if not kickoff_ts:
            kickoff_ts = int(dt.timestamp())
    except Exception:
        pass

    teams_data = pred_payload.get("teams", {})
    h_data = teams_data.get("home", {})
    a_data = teams_data.get("away", {})
    preds = pred_payload.get("predictions", {})
    h2h_list = pred_payload.get("h2h", []) or []

    h_league = h_data.get("league", {}) or {}
    a_league = a_data.get("league", {}) or {}

    h_gf_raw = ((h_league.get("goals") or {}).get("for") or {}).get("average", {}).get("home")
    a_gf_raw = ((a_league.get("goals") or {}).get("for") or {}).get("average", {}).get("away")
    if h_gf_raw is None and a_gf_raw is None:
        return None

    h_gf_home = safe_float(h_gf_raw, 1.35)
    h_ga_home = safe_float(((h_league.get("goals") or {}).get("against") or {}).get("average", {}).get("home"), 1.15)
    a_gf_away = safe_float(a_gf_raw, 1.15)
    a_ga_away = safe_float(((a_league.get("goals") or {}).get("against") or {}).get("average", {}).get("away"), 1.35)

    h_l5 = h_data.get("last_5", {}) or {}
    a_l5 = a_data.get("last_5", {}) or {}

    h_l5_gf = safe_float(((h_l5.get("goals") or {}).get("for") or {}).get("average"), h_gf_home)
    h_l5_ga = safe_float(((h_l5.get("goals") or {}).get("against") or {}).get("average"), h_ga_home)
    a_l5_gf = safe_float(((a_l5.get("goals") or {}).get("for") or {}).get("average"), a_gf_away)
    a_l5_ga = safe_float(((a_l5.get("goals") or {}).get("against") or {}).get("average"), a_ga_away)

    h_form_pct = safe_float(h_l5.get("form"), 50.0)
    a_form_pct = safe_float(a_l5.get("form"), 50.0)
    h_att_pct = safe_float(h_l5.get("att"), 50.0)
    a_att_pct = safe_float(a_l5.get("att"), 50.0)
    h_def_pct = safe_float(h_l5.get("def"), 50.0)
    a_def_pct = safe_float(a_l5.get("def"), 50.0)

    is_volatile = (
        abs(h_l5_gf - h_gf_home) > 1.30
        or abs(a_l5_gf - a_gf_away) > 1.30
        or abs(h_l5_ga - h_ga_home) > 1.30
        or abs(a_l5_ga - a_ga_away) > 1.30
    )

    xg_home = (0.55 * ((h_gf_home + a_ga_away) / 2.0) + 0.45 * ((h_l5_gf + a_l5_ga) / 2.0)) * 1.04
    xg_away = (0.55 * ((a_gf_away + h_ga_home) / 2.0) + 0.45 * ((a_l5_gf + h_l5_ga) / 2.0)) * 0.97

    form_edge = max(-0.08, min(0.08, (h_form_pct - a_form_pct) / 600.0))
    xg_home = max(0.28, xg_home * (1.0 + form_edge))
    xg_away = max(0.24, xg_away * (1.0 - form_edge))
    total_xg = xg_home + xg_away

    poiss = compute_poisson_markets(xg_home, xg_away)

    api_p_h = safe_float((preds.get("percent") or {}).get("home"), poiss["ms1"] * 100) / 100.0
    api_p_d = safe_float((preds.get("percent") or {}).get("draw"), poiss["msx"] * 100) / 100.0
    api_p_a = safe_float((preds.get("percent") or {}).get("away"), poiss["ms2"] * 100) / 100.0
    if api_p_h + api_p_d + api_p_a > 0.5:
        blended_h = 0.70 * poiss["ms1"] + 0.30 * api_p_h
        blended_d = 0.70 * poiss["msx"] + 0.30 * api_p_d
        blended_a = 0.70 * poiss["ms2"] + 0.30 * api_p_a
        norm = blended_h + blended_d + blended_a
        poiss["ms1"] = blended_h / norm
        poiss["msx"] = blended_d / norm
        poiss["ms2"] = blended_a / norm
        poiss["dc1x"] = poiss["ms1"] + poiss["msx"]
        poiss["dcx2"] = poiss["ms2"] + poiss["msx"]

    h2h_recent = h2h_list[:5]
    h2h_over25 = h2h_under35 = h2h_btts = h2h_total_goals = 0
    for m in h2h_recent:
        g = m.get("goals") or {}
        gh, ga = g.get("home"), g.get("away")
        if isinstance(gh, int) and isinstance(ga, int):
            h2h_total_goals += (gh + ga)
            if gh + ga >= 3:
                h2h_over25 += 1
            if gh + ga <= 3:
                h2h_under35 += 1
            if gh >= 1 and ga >= 1:
                h2h_btts += 1
    h2h_count = len(h2h_recent)
    h2h_avg_goals = round(h2h_total_goals / h2h_count, 2) if h2h_count > 0 else None

    base_info = {
        "fixture_id": fx.get("id"),
        "league_id": league_id,
        "league": f"{league_name}" + (f" ({country})" if country and country != "World" else ""),
        "league_priority": PRIORITY_LEAGUES.get(league_id, 40),
        "kickoff": kickoff_time,
        "kickoff_ts": kickoff_ts,
        "home": home_name,
        "away": away_name,
        "metrics": {
            "xg_home": round(xg_home, 2),
            "xg_away": round(xg_away, 2),
            "home_form": translate_form(h_league.get("form")),
            "away_form": translate_form(a_league.get("form")),
            "home_form_pct": int(round(h_form_pct)),
            "away_form_pct": int(round(a_form_pct)),
            "home_att_pct": int(round(h_att_pct)),
            "away_att_pct": int(round(a_att_pct)),
            "home_def_pct": int(round(h_def_pct)),
            "away_def_pct": int(round(a_def_pct)),
            "prob_ms1": int(round(poiss["ms1"] * 100)),
            "prob_msx": int(round(poiss["msx"] * 100)),
            "prob_ms2": int(round(poiss["ms2"] * 100)),
            "prob_over15": int(round(poiss["over15"] * 100)),
            "prob_over25": int(round(poiss["over25"] * 100)),
            "prob_under25": int(round(poiss["under25"] * 100)),
            "prob_under35": int(round(poiss["under35"] * 100)),
            "prob_btts": int(round(poiss["btts_yes"] * 100)),
            "prob_btts_no": int(round(poiss["btts_no"] * 100)),
            "odd_under35": None,
            "h2h_avg_goals": h2h_avg_goals,
            "h2h_count": h2h_count,
            "home_goals_avg": round(h_gf_home, 2),
            "away_goals_avg": round(a_gf_away, 2),
        },
        "safe_angles": [],
        "value_angles": [],
    }

    # --- 1. SAGLAM KUPON ADAYLARI ---
    vol_pen = -5.5 if is_volatile else 0.0

    def safe_sweet_bonus(prob_val):
        eo = estimate_fair_odd(prob_val)
        if SAFE_SWEET_MIN <= eo <= SAFE_SWEET_MAX:
            return 8.0
        if SAFE_MIN_ODDS <= eo < SAFE_SWEET_MIN or SAFE_SWEET_MAX < eo <= SAFE_MAX_ODDS:
            return 3.0
        if eo < SAFE_MIN_ODDS:
            return -12.0
        return 0.0

    if poiss["under35"] >= 0.72 and total_xg <= 2.50:
        h2h_b = 3.0 if (h2h_count >= 3 and h2h_under35 >= 3) else 0.0
        base_info["safe_angles"].append({
            "coupon_type": "safe", "pick": "3.5 Alt", "pick_key": "under35",
            "prob": poiss["under35"], "confidence": int(round(min(89, poiss["under35"] * 100))),
            "est_odds": estimate_fair_odd(poiss["under35"]),
            "pre_score": round(poiss["under35"] * 100 + h2h_b + safe_sweet_bonus(poiss["under35"]) + vol_pen + 2.0, 2),
        })
    if poiss["over15"] >= 0.72 and total_xg >= 2.35:
        h2h_b = 2.5 if (h2h_count >= 3 and h2h_over25 >= 2) else 0.0
        base_info["safe_angles"].append({
            "coupon_type": "safe", "pick": "1.5 Üst", "pick_key": "over15",
            "prob": poiss["over15"], "confidence": int(round(min(88, poiss["over15"] * 100))),
            "est_odds": estimate_fair_odd(poiss["over15"]),
            "pre_score": round(poiss["over15"] * 100 + h2h_b + safe_sweet_bonus(poiss["over15"]) + vol_pen + 1.5, 2),
        })
    if poiss["under25"] >= 0.64 and total_xg <= 2.05:
        h2h_b = 3.0 if (h2h_count >= 3 and h2h_over25 <= 1) else 0.0
        base_info["safe_angles"].append({
            "coupon_type": "safe", "pick": "2.5 Alt", "pick_key": "under25",
            "prob": poiss["under25"], "confidence": int(round(min(84, poiss["under25"] * 100))),
            "est_odds": estimate_fair_odd(poiss["under25"]),
            "pre_score": round(poiss["under25"] * 100 + h2h_b + safe_sweet_bonus(poiss["under25"]) + vol_pen + 2.0, 2),
        })
    if 0.65 <= poiss["dc1x"] <= 0.85 and h_form_pct >= 40:
        form_b = 3.0 if h_form_pct >= a_form_pct + 10 else 0.0
        base_info["safe_angles"].append({
            "coupon_type": "safe", "pick": "1X Çifte Şans", "pick_key": "dc1x",
            "prob": poiss["dc1x"], "confidence": int(round(min(87, poiss["dc1x"] * 100))),
            "est_odds": estimate_fair_odd(poiss["dc1x"]),
            "pre_score": round(poiss["dc1x"] * 100 + form_b + safe_sweet_bonus(poiss["dc1x"]) + vol_pen + 1.5, 2),
        })
    if 0.65 <= poiss["dcx2"] <= 0.85 and a_form_pct >= 45:
        form_b = 3.5 if a_form_pct >= h_form_pct + 10 else 0.0
        base_info["safe_angles"].append({
            "coupon_type": "safe", "pick": "X2 Çifte Şans", "pick_key": "dcx2",
            "prob": poiss["dcx2"], "confidence": int(round(min(86, poiss["dcx2"] * 100))),
            "est_odds": estimate_fair_odd(poiss["dcx2"]),
            "pre_score": round(poiss["dcx2"] * 100 + form_b + safe_sweet_bonus(poiss["dcx2"]) + vol_pen + 2.0, 2),
        })
    if 0.60 <= poiss["ms1"] <= 0.78 and h_form_pct >= 55:
        base_info["safe_angles"].append({
            "coupon_type": "safe", "pick": "MS 1", "pick_key": "ms1",
            "prob": poiss["ms1"], "confidence": int(round(min(85, poiss["ms1"] * 100))),
            "est_odds": estimate_fair_odd(poiss["ms1"]),
            "pre_score": round(poiss["ms1"] * 100 + safe_sweet_bonus(poiss["ms1"]) + vol_pen + 3.0, 2),
        })
    if 0.60 <= poiss["ms2"] <= 0.78 and a_form_pct >= 55:
        base_info["safe_angles"].append({
            "coupon_type": "safe", "pick": "MS 2", "pick_key": "ms2",
            "prob": poiss["ms2"], "confidence": int(round(min(85, poiss["ms2"] * 100))),
            "est_odds": estimate_fair_odd(poiss["ms2"]),
            "pre_score": round(poiss["ms2"] * 100 + safe_sweet_bonus(poiss["ms2"]) + vol_pen + 3.5, 2),
        })

    # --- 2. FIRSAT / DEGER KUPONU ADAYLARI ---
    if poiss["btts_yes"] >= 0.52 and xg_home >= 0.90 and xg_away >= 0.80:
        h2h_b = 3.5 if (h2h_count >= 3 and h2h_btts >= 3) else 0.0
        base_info["value_angles"].append({
            "coupon_type": "value", "pick": "KG Var", "pick_key": "btts_yes",
            "prob": poiss["btts_yes"], "confidence": int(round(min(80, poiss["btts_yes"] * 100))),
            "est_odds": estimate_fair_odd(poiss["btts_yes"]),
            "pre_score": round(poiss["btts_yes"] * 100 + h2h_b, 2),
        })
    if poiss["btts_no"] >= 0.55 and (xg_home <= 0.88 or xg_away <= 0.75):
        h2h_b = 3.0 if (h2h_count >= 3 and h2h_btts <= 1) else 0.0
        base_info["value_angles"].append({
            "coupon_type": "value", "pick": "KG Yok", "pick_key": "btts_no",
            "prob": poiss["btts_no"], "confidence": int(round(min(80, poiss["btts_no"] * 100))),
            "est_odds": estimate_fair_odd(poiss["btts_no"]),
            "pre_score": round(poiss["btts_no"] * 100 + h2h_b, 2),
        })
    if poiss["over25"] >= 0.53 and total_xg >= 2.55:
        h2h_b = 3.5 if (h2h_count >= 3 and h2h_over25 >= 3) else 0.0
        base_info["value_angles"].append({
            "coupon_type": "value", "pick": "2.5 Üst", "pick_key": "over25",
            "prob": poiss["over25"], "confidence": int(round(min(82, poiss["over25"] * 100))),
            "est_odds": estimate_fair_odd(poiss["over25"]),
            "pre_score": round(poiss["over25"] * 100 + h2h_b, 2),
        })
    if poiss["under25"] >= 0.55 and total_xg <= 2.30:
        h2h_b = 3.5 if (h2h_count >= 3 and h2h_over25 <= 1) else 0.0
        base_info["value_angles"].append({
            "coupon_type": "value", "pick": "2.5 Alt", "pick_key": "under25",
            "prob": poiss["under25"], "confidence": int(round(min(80, poiss["under25"] * 100))),
            "est_odds": estimate_fair_odd(poiss["under25"]),
            "pre_score": round(poiss["under25"] * 100 + h2h_b + 1.0, 2),
        })
    if 0.46 <= poiss["ms1"] <= 0.64:
        form_b = 3.5 if (h_form_pct - a_form_pct) >= 15 else 0.0
        base_info["value_angles"].append({
            "coupon_type": "value", "pick": "MS 1", "pick_key": "ms1",
            "prob": poiss["ms1"], "confidence": int(round(poiss["ms1"] * 100)),
            "est_odds": estimate_fair_odd(poiss["ms1"]),
            "pre_score": round(poiss["ms1"] * 100 + form_b + 2.0, 2),
        })
    if 0.45 <= poiss["ms2"] <= 0.64:
        form_b = 4.0 if (a_form_pct - h_form_pct) >= 15 else 0.0
        base_info["value_angles"].append({
            "coupon_type": "value", "pick": "MS 2", "pick_key": "ms2",
            "prob": poiss["ms2"], "confidence": int(round(poiss["ms2"] * 100)),
            "est_odds": estimate_fair_odd(poiss["ms2"]),
            "pre_score": round(poiss["ms2"] * 100 + form_b + 2.5, 2),
        })
    if 0.54 <= poiss["dc1x"] <= 0.64 and h_form_pct >= a_form_pct:
        base_info["value_angles"].append({
            "coupon_type": "value", "pick": "1X Çifte Şans", "pick_key": "dc1x",
            "prob": poiss["dc1x"], "confidence": int(round(poiss["dc1x"] * 100)),
            "est_odds": estimate_fair_odd(poiss["dc1x"]),
            "pre_score": round(poiss["dc1x"] * 100, 2),
        })
    if 0.54 <= poiss["dcx2"] <= 0.64 and a_form_pct >= h_form_pct:
        base_info["value_angles"].append({
            "coupon_type": "value", "pick": "X2 Çifte Şans", "pick_key": "dcx2",
            "prob": poiss["dcx2"], "confidence": int(round(poiss["dcx2"] * 100)),
            "est_odds": estimate_fair_odd(poiss["dcx2"]),
            "pre_score": round(poiss["dcx2"] * 100 + 1.0, 2),
        })

    base_info["safe_angles"].sort(key=lambda x: x["pre_score"], reverse=True)
    base_info["value_angles"].sort(key=lambda x: x["pre_score"], reverse=True)

    if not base_info["safe_angles"] and not base_info["value_angles"]:
        return None
    return base_info


def _collect_market_odds(bookmakers, bet_id, exact_bet_name, accepted_values):
    pref_vals = []
    all_vals = []
    accepted_lower = {v.lower() for v in accepted_values}
    target_name = exact_bet_name.lower()

    for bm in bookmakers:
        bm_id = bm.get("id")
        for bet in bm.get("bets", []):
            b_id = bet.get("id")
            b_name = str(bet.get("name") or "").strip().lower()
            if b_id != bet_id and b_name != target_name:
                continue
            if "half" in b_name or "1st" in b_name or "2nd" in b_name:
                continue
            for v in bet.get("values", []):
                val_str = str(v.get("value") or "").strip().lower()
                if val_str in accepted_lower:
                    o = safe_float(v.get("odd"), 0.0)
                    if 1.01 <= o <= 25.0:
                        all_vals.append(o)
                        if bm_id in PREFERRED_BOOKMAKERS:
                            pref_vals.append(o)

    chosen = pref_vals if pref_vals else all_vals
    if not chosen:
        return None
    return round(float(statistics.median(chosen)), 2)


def extract_all_market_odds(odds_resp):
    """API-Football /odds yedek cekicisi (yasal Iddaa marjina x0.91 kalibre edilir)."""
    result = {}
    if not odds_resp or not isinstance(odds_resp, list):
        return result

    bookmakers = []
    for entry in odds_resp:
        bookmakers.extend(entry.get("bookmakers") or [])
    if not bookmakers:
        return result

    ms1 = _collect_market_odds(bookmakers, 1, "Match Winner", {"Home", "1"})
    msx = _collect_market_odds(bookmakers, 1, "Match Winner", {"Draw", "X"})
    ms2 = _collect_market_odds(bookmakers, 1, "Match Winner", {"Away", "2"})

    if ms1:
        result["ms1"] = ms1
    if msx:
        result["msx"] = msx
    if ms2:
        result["ms2"] = ms2

    dc1x = _collect_market_odds(bookmakers, 12, "Double Chance", {"Home/Draw", "1X", "Home or Draw"})
    if ms1 and msx:
        derived_1x = round(max(1.02, (1.0 / ((1.0 / ms1) + (1.0 / msx))) * 0.99), 2)
        if dc1x is None or dc1x >= ms1:
            dc1x = derived_1x
    if dc1x:
        result["dc1x"] = dc1x

    dcx2 = _collect_market_odds(bookmakers, 12, "Double Chance", {"Draw/Away", "X2", "Draw or Away"})
    if ms2 and msx:
        derived_x2 = round(max(1.02, (1.0 / ((1.0 / ms2) + (1.0 / msx))) * 0.99), 2)
        if dcx2 is None or dcx2 >= ms2:
            dcx2 = derived_x2
    if dcx2:
        result["dcx2"] = dcx2

    for key, val_name in [
        ("over15", "Over 1.5"),
        ("over25", "Over 2.5"),
        ("under25", "Under 2.5"),
        ("under35", "Under 3.5"),
    ]:
        o = _collect_market_odds(bookmakers, 5, "Goals Over/Under", {val_name})
        if o:
            result[key] = o

    btts_y = _collect_market_odds(bookmakers, 8, "Both Teams Score", {"Yes"})
    btts_n = _collect_market_odds(bookmakers, 8, "Both Teams Score", {"No"})
    if btts_y:
        result["btts_yes"] = btts_y
    if btts_n:
        result["btts_no"] = btts_n

    legal_result = {k: to_iddaa_odds(v) for k, v in result.items()}
    if "dc1x" in legal_result and "ms1" in legal_result and legal_result["dc1x"] >= legal_result["ms1"]:
        legal_result["dc1x"] = max(1.02, round(legal_result["ms1"] - 0.06, 2))
    if "dcx2" in legal_result and "ms2" in legal_result and legal_result["dcx2"] >= legal_result["ms2"]:
        legal_result["dcx2"] = max(1.02, round(legal_result["ms2"] - 0.06, 2))

    return legal_result


def score_angle_for_coupon(angle, market_odds_dict, is_live_iddaa=False):
    pk = angle["pick_key"]
    ctype = angle["coupon_type"]
    real_odd = market_odds_dict.get(pk)
    if real_odd is not None:
        odd = real_odd
        src = "piyasa"
    else:
        odd = angle["est_odds"]
        src = "model"

    if ctype == "safe":
        if odd < SAFE_MIN_ODDS or odd > SAFE_MAX_ODDS:
            return None
        sweet_min, sweet_max = SAFE_SWEET_MIN, SAFE_SWEET_MAX
    else:
        if odd < VALUE_MIN_ODDS or odd > VALUE_MAX_ODDS:
            return None
        sweet_min, sweet_max = VALUE_SWEET_MIN, VALUE_SWEET_MAX

    prob = angle["prob"]
    ev_pct = round(((prob * odd) - 1.0) * 100.0, 1)

    if src == "piyasa" and ev_pct < -18.0:
        return None

    sweet_bonus = (8.0 if ctype == "safe" else 4.5) if (sweet_min <= odd <= sweet_max) else 0.0
    live_bonus = 3.5 if (src == "piyasa" and is_live_iddaa) else (1.5 if src == "piyasa" else 0.0)

    if ctype == "safe":
        ev_bonus = max(-6.0, min(10.0, ev_pct * 0.6))
        final_score = round((prob * 100.0) + ev_bonus + sweet_bonus + live_bonus, 2)
    else:
        ev_bonus = max(-8.0, min(18.0, ev_pct * 1.0))
        final_score = round((prob * 100.0) + ev_bonus + sweet_bonus + live_bonus, 2)

    out = dict(angle)
    out["odds"] = odd
    out["odds_source"] = src
    out["ev_pct"] = ev_pct
    out["final_score"] = final_score
    return out


def build_final_pick(match_info, angle, market_odds_dict):
    ctype = angle["coupon_type"]
    conf = angle["confidence"]
    odd = angle["odds"]
    ev = angle["ev_pct"]

    if ctype == "safe":
        risk = "Düşük Risk"
    else:
        risk = "Yüksek Oran / Değer" if (odd >= 2.00 or ev >= 8.0) else "Orta Risk / Değer"

    metrics_copy = dict(match_info["metrics"])
    if market_odds_dict.get("under35"):
        metrics_copy["odd_under35"] = market_odds_dict["under35"]

    return {
        "fixture_id": match_info["fixture_id"],
        "league_id": match_info["league_id"],
        "league": match_info["league"],
        "kickoff": match_info["kickoff"],
        "home": match_info["home"],
        "away": match_info["away"],
        "coupon_type": ctype,
        "pick": angle["pick"],
        "pick_key": angle["pick_key"],
        "confidence": conf,
        "risk": risk,
        "odds": odd,
        "odds_source": angle["odds_source"],
        "ev_pct": ev,
        "score_rank": angle["final_score"],
        "metrics": metrics_copy,
        "injuries": [],
        "analysis": "",
    }


def select_dual_coupons(safe_pool, value_pool):
    safe_sorted = sorted(safe_pool, key=lambda x: x["score_rank"], reverse=True)
    value_sorted = sorted(value_pool, key=lambda x: x["score_rank"], reverse=True)

    used_fids = set()
    global_league_counts = defaultdict(int)

    def pick_for_coupon(pool, target_n, max_same_market=2):
        chosen = []
        market_counts = defaultdict(int)
        local_leagues = defaultdict(int)

        for item in pool:
            if len(chosen) >= target_n:
                break
            fid = item["fixture_id"]
            lid = item["league_id"]
            pk = item["pick_key"]
            if fid in used_fids:
                continue
            if local_leagues[lid] >= 1 or global_league_counts[lid] >= MAX_PER_LEAGUE_PICK:
                continue
            if market_counts[pk] >= 1 and len(chosen) < target_n - 1:
                continue
            if market_counts[pk] >= max_same_market:
                continue
            chosen.append(item)
            used_fids.add(fid)
            local_leagues[lid] += 1
            global_league_counts[lid] += 1
            market_counts[pk] += 1

        if len(chosen) < target_n:
            for item in pool:
                if len(chosen) >= target_n:
                    break
                fid = item["fixture_id"]
                if fid in used_fids:
                    continue
                chosen.append(item)
                used_fids.add(fid)
                global_league_counts[item["league_id"]] += 1

        return chosen

    safe_picks = pick_for_coupon(safe_sorted, SAFE_COUPON_SIZE, max_same_market=2)
    value_picks = pick_for_coupon(value_sorted, VALUE_COUPON_SIZE, max_same_market=2)
    return safe_picks, value_picks


def calc_total_odds(picks):
    if not picks:
        return 0.0
    prod = 1.0
    for p in picks:
        prod *= max(1.01, float(p.get("odds") or 1.01))
    return round(prod, 2)


def enrich_injuries(pick_obj, inj_resp):
    if not inj_resp or not isinstance(inj_resp, list):
        return
    seen = set()
    items = []
    for row in inj_resp:
        player = (row.get("player") or {}).get("name")
        team = (row.get("team") or {}).get("name", "")
        reason = (row.get("player") or {}).get("reason", "Eksik")
        if player and player not in seen:
            seen.add(player)
            short_team = team.split(" ")[0] if team else ""
            items.append(f"{player} ({short_team} - {reason})")
        if len(items) >= 4:
            break
    pick_obj["injuries"] = items


def build_rule_based_turkish_analysis(p):
    m = p["metrics"]
    total_xg = round(m["xg_home"] + m["xg_away"], 2)
    pk = p["pick_key"]
    parts = []

    if pk == "under35":
        parts.append(f"Kontrollü ve düşük tempolu maç profili: toplam beklenen gol {total_xg} xG ({m['xg_home']} - {m['xg_away']}), 3.5 Alt olasılığı %{m['prob_under35']} seviyesinde.")
    elif pk == "under25":
        parts.append(f"Savunma ağırlıklı eşleşme: model toplam {total_xg} xG ve %{m['prob_under25']} 2.5 Alt (3.5 Alt %{m['prob_under35']}) olasılığı üretiyor.")
    elif pk == "btts_no":
        parts.append(f"Tek taraflı skor profili: {m['xg_home']} - {m['xg_away']} xG dengesiyle KG Yok ihtimali %{m['prob_btts_no']} öne çıkıyor.")
    elif pk == "btts_yes":
        parts.append(f"İki takımın da hücum üretimi güçlü: {m['xg_home']} - {m['xg_away']} xG ve %{m['prob_btts']} KG Var olasılığı hesaplanıyor.")
    elif pk in ("over15", "over25"):
        parts.append(f"Yüksek tempo beklentisi: toplam {total_xg} xG ({m['xg_home']} - {m['xg_away']}), 1.5 Üst %{m['prob_over15']} ve 2.5 Üst %{m['prob_over25']}.")
    else:
        parts.append(f"Son 5 maç formu %{m['home_form_pct']} - %{m['away_form_pct']} ve 1-X-2 dağılımı %{m['prob_ms1']}/%{m['prob_msx']}/%{m['prob_ms2']}; @{p['odds']} oranıyla '{p['pick']}' öne çıkıyor.")

    if m["h2h_avg_goals"] is not None and m["h2h_count"] >= 3:
        parts.append(f"Son {m['h2h_count']} karşılaşmada maç başı {m['h2h_avg_goals']} gol ortalaması görüldü.")

    ev = p.get("ev_pct", 0)
    if ev >= 3.0:
        parts.append(f"Yasal orana göre +%{ev} istatistiksel değer (+EV) taşıyor.")

    if p["injuries"]:
        parts.append(f"Eksikler: {', '.join(p['injuries'][:2])}.")

    return " ".join(parts)


def maybe_polish_with_gemini(picks, gemini_key):
    if not gemini_key or not picks:
        return

    compact = []
    for i, p in enumerate(picks):
        compact.append({
            "index": i,
            "coupon": "Sağlam Kupon" if p["coupon_type"] == "safe" else "Fırsat Kuponu",
            "match": f"{p['home']} - {p['away']}",
            "league": p["league"],
            "pick": p["pick"],
            "odds": p["odds"],
            "confidence": p["confidence"],
            "ev_pct": p.get("ev_pct", 0),
            "metrics": p["metrics"],
            "injuries": p["injuries"],
        })

    prompt = (
        f"Aşağıdaki {len(picks)} futbol maçının (Sağlam Kupon ve Fırsat Kuponu) istatistiklerine bakarak her maç için "
        "EN FAZLA 2-3 kısa cümlelik, abartısız, tamamen verilere dayalı Türkçe taktik analiz yaz. "
        "Düşük gol beklentili (2.5 Alt, 3.5 Alt, KG Yok) maçlarda savunma ve düşük xG dengesini, gollü maçlarda hücum temposunu vurgula. "
        "Kesin kazanır veya banko gibi ifadeler kullanma. "
        "Sadece geçerli bir JSON dizisi döndür: [{\"index\": 0, \"analysis\": \"...\"}, ...].\n\n"
        + json.dumps(compact, ensure_ascii=False)
    )

    url = f"https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash:generateContent?key={gemini_key}"
    payload = {
        "contents": [{"parts": [{"text": prompt}]}],
        "generationConfig": {"temperature": 0.4, "responseMimeType": "application/json"},
    }
    try:
        r = requests.post(url, json=payload, timeout=25)
        r.raise_for_status()
        body = r.json()
        text = body["candidates"][0]["content"]["parts"][0]["text"]
        arr = json.loads(text)
        for item in arr:
            idx = item.get("index")
            txt = (item.get("analysis") or "").strip()
            if isinstance(idx, int) and 0 <= idx < len(picks) and txt:
                picks[idx]["analysis"] = txt
        print("[OK] Gemini ile Turkce taktik analizler zenginlestirildi.")
    except Exception as e:
        print(f"[BILGI] Gemini atlandi, kural tabanli analiz kullaniliyor: {e}")


def run_pipeline():
    api_key = os.environ.get("API_FOOTBALL_KEY", "").strip()
    gemini_key = os.environ.get("GEMINI_API_KEY", "").strip()
    event_name = os.environ.get("GITHUB_EVENT_NAME", "").strip()

    if not api_key:
        print("[HATA] API_FOOTBALL_KEY ortami tanimli degil! GitHub Secrets kismina ekleyin.", file=sys.stderr)
        sys.exit(1)

    now_tr = datetime.now(TR_TZ)
    today_iso = now_tr.strftime("%Y-%m-%d")
    out_path = os.path.join("data", "gunun-maclari.json")
    karne_path = os.path.join("data", "gecmis-karne.json")

    if event_name == "schedule" and already_refreshed_this_morning(out_path, today_iso):
        print(f"[ATLANDI] {today_iso} gunu icin sabah bulteni zaten guncel. API kotasi korundu.")
        return

    print(f"[BASLADI] {today_iso} ({now_tr.strftime('%H:%M')} TR) Ikili Kupon Motoru v6 (Canli Iddaa + 10/dk Hiz Korumasi)...")

    # 1. Once Canli Iddaa & Nesine yasal bultenini cek (0 API-Football kredisi!)
    legal_bulten = fetch_turkish_legal_bulten()
    has_live_legal = len(legal_bulten) > 0

    # 2. Gunun fiksturu (1 API-Football istegi)
    fixtures = api_get("/fixtures", {"date": today_iso, "timezone": "Europe/Istanbul"}, api_key)
    if not fixtures:
        print("[UYARI] API-Football'dan fikstur donmedi. Mevcut dosya korunuyor.", file=sys.stderr)
        return

    # 3. Varsa dunun sonuclarini tek istekte karnele
    scorecard = update_yesterday_scorecard(out_path, karne_path, today_iso, api_key)

    rem = API_QUOTA["remaining"]
    max_cands, max_fallback_odds, fetch_injuries = compute_dynamic_budget(rem, has_live_legal)
    print(f"[KOTA] Kalan hak: {rem}/{API_QUOTA['limit']} | Canli Yasal Bulten: {len(legal_bulten)} mac -> Plan: {max_cands} mac tara, max {max_fallback_odds} yedek /odds, sakatlik={'Evet' if fetch_injuries else 'Hayir'}")

    if max_cands <= 0:
        print("[UYARI] Yeterli gunluk API hakki kalmadi. Mevcut bulten korunuyor.", file=sys.stderr)
        return

    now_ts = int(now_tr.timestamp())
    upcoming = [
        f for f in fixtures
        if ((f.get("fixture") or {}).get("status") or {}).get("short") == "NS"
        and (((f.get("fixture") or {}).get("timestamp") or 0) > now_ts + 900)
    ]

    candidates = select_diverse_candidates(upcoming, today_iso, max_cands, MAX_PER_LEAGUE_SCAN)
    scanned_leagues = sorted(set((f.get("league") or {}).get("name", "?") for f in candidates))
    print(f"[BILGI] {len(upcoming)} uygun mac bulundu. {len(scanned_leagues)} farkli ligden {len(candidates)} mac taraniyor...")

    # 4. Adaylar icin /predictions cek (dakikalik 10 istek limiti korumali!)
    evaluated = {}
    safe_pre = []
    value_pre = []
    min_reserve = max_fallback_odds + (SAFE_COUPON_SIZE + VALUE_COUPON_SIZE if fetch_injuries else 0) + 3

    scanned_actual = 0
    for fx in candidates:
        if API_QUOTA["remaining"] is not None and API_QUOTA["remaining"] <= min_reserve:
            print(f"[KOTA KORUMA] Kalan hak {API_QUOTA['remaining']}; tarama {scanned_actual}. macta durduruldu.")
            break
        fid = (fx.get("fixture") or {}).get("id")
        if not fid:
            continue
        pred_list = api_get("/predictions", {"fixture": fid}, api_key)
        scanned_actual += 1
        if not pred_list:
            continue
        info = evaluate_fixture_dual_coupons(fx, pred_list[0])
        if info is not None:
            evaluated[fid] = info
            if info["safe_angles"]:
                safe_pre.append((info["safe_angles"][0]["pre_score"], fid))
            if info["value_angles"]:
                value_pre.append((info["value_angles"][0]["pre_score"], fid))

    # 5. Tum taranan maclari ONCE canli Iddaa/Nesine oranlariyla (0 kredi!) eslestir;
    # sadece eslesmeyen en iyi finalistler icin yedek API-Football /odds kullan.
    safe_pre.sort(key=lambda x: x[0], reverse=True)
    value_pre.sort(key=lambda x: x[0], reverse=True)

    safe_pool = []
    value_pool = []
    live_matched_count = 0
    fallback_odds_used = 0
    processed_fids = set()

    # En iyi adaylari sirala
    priority_fids = []
    max_len = max(len(safe_pre), len(value_pre))
    for i in range(max_len):
        if i < len(safe_pre) and safe_pre[i][1] not in processed_fids:
            priority_fids.append(safe_pre[i][1])
            processed_fids.add(safe_pre[i][1])
        if i < len(value_pre) and value_pre[i][1] not in processed_fids:
            priority_fids.append(value_pre[i][1])
            processed_fids.add(value_pre[i][1])

    for fid in priority_fids:
        info = evaluated[fid]
        m_odds = lookup_legal_odds_for_match(info["home"], info["away"], info["kickoff_ts"], legal_bulten)
        is_live = len(m_odds) > 0
        if is_live:
            live_matched_count += 1
        elif fallback_odds_used < max_fallback_odds and (API_QUOTA["remaining"] is None or API_QUOTA["remaining"] > 6):
            odds_resp = api_get("/odds", {"fixture": fid}, api_key)
            m_odds = extract_all_market_odds(odds_resp)
            fallback_odds_used += 1

        best_safe = None
        for ang in info["safe_angles"]:
            sc = score_angle_for_coupon(ang, m_odds, is_live_iddaa=is_live)
            if sc and (best_safe is None or sc["final_score"] > best_safe["final_score"]):
                best_safe = sc
        if best_safe:
            safe_pool.append(build_final_pick(info, best_safe, m_odds))

        best_val = None
        for ang in info["value_angles"]:
            sc = score_angle_for_coupon(ang, m_odds, is_live_iddaa=is_live)
            if sc and (best_val is None or sc["final_score"] > best_val["final_score"]):
                best_val = sc
        if best_val:
            value_pool.append(build_final_pick(info, best_val, m_odds))

    print(f"[ORAN OZET] {len(evaluated)} adaydan {live_matched_count} mac canli Iddaa/Nesine ile eslesti, {fallback_odds_used} yedek /odds kullanildi.")

    # 6. Iki ayri benzersiz kuponu sec
    safe_picks, value_picks = select_dual_coupons(safe_pool, value_pool)
    all_picks = safe_picks + value_picks

    if not all_picks:
        print("[UYARI] Kriterleri saglayan mac bulunamadi. Mevcut dosya korunuyor.", file=sys.stderr)
        return

    # 7. Secilen son maclar icin sakatlik + analiz
    for pick in all_picks:
        if fetch_injuries and (API_QUOTA["remaining"] is None or API_QUOTA["remaining"] > 3):
            inj = api_get("/injuries", {"fixture": pick["fixture_id"]}, api_key)
            enrich_injuries(pick, inj)
        pick["analysis"] = build_rule_based_turkish_analysis(pick)
        u35_txt = f" | 3.5 Alt @{pick['metrics'].get('odd_under35')}" if pick["metrics"].get("odd_under35") else ""
        print(f"[SECILDI] [{pick['coupon_type'].upper():5s}] {pick['home']} - {pick['away']} ({pick['league']}) | {pick['pick']} @{pick['odds']} ({pick['odds_source']}) | Guven %{pick['confidence']} | EV {pick['ev_pct']:+}%{u35_txt}")

    maybe_polish_with_gemini(all_picks, gemini_key)

    safe_total_odds = calc_total_odds(safe_picks)
    value_total_odds = calc_total_odds(value_picks)
    odds_tag = "Canlı İddaa" if live_matched_count > 0 else "Yasal Oran"

    output = {
        "date": today_iso,
        "updated_at": now_tr.strftime("%d.%m.%Y %H:%M"),
        "engine": f"İkili Kupon • {odds_tag} ({scanned_actual} Maç / {len(scanned_leagues)} Lig)" + (" + Gemini AI" if gemini_key else ""),
        "scanned_matches": scanned_actual,
        "scorecard": scorecard,
        "coupons": {
            "safe": {
                "title": "SAĞLAM KUPON",
                "subtitle": "Yüksek ihtimalli tamponlu seçimler (3.5 Alt / 1.5 Üst / ÇS)",
                "total_odds": safe_total_odds,
                "picks": safe_picks,
            },
            "value": {
                "title": "FIRSAT KUPONU",
                "subtitle": "İstatistiksel değerli (+EV) Alt/Üst, KG ve taraf seçimleri",
                "total_odds": value_total_odds,
                "picks": value_picks,
            },
        },
        "picks": all_picks,
    }

    os.makedirs("data", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(output, f, ensure_ascii=False, indent=2)

    print(
        f"[TAMAMLANDI] Saglam: {len(safe_picks)} mac (@{safe_total_odds}) | "
        f"Firsat: {len(value_picks)} mac (@{value_total_odds}) | "
        f"Harcanan API: {API_QUOTA['used_this_run']} | Kalan: {API_QUOTA['remaining']}"
    )


if __name__ == "__main__":
    run_pipeline()
