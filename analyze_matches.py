#!/usr/bin/env python3
"""
KUPON-2049 // Gunluk 2x3 Saglam Kupon Analiz Botu (v7 - Piyasa Onayli & Tuzak Elemeli)
Ozellikler:
- Surpriz/Firsat kuponu kaldirildi; yerine 2 ayri 3'er maclik SAGLAM KUPON (toplam 6 benzersiz mac):
    * SAGLAM 1 (3 Mac): En yuksek model + piyasa uzlasisina sahip, sifir volatiliteli 3 ana secim.
    * SAGLAM 2 (3 Mac): Saglam 1'de olmayan sonraki en tutarli 3 alternatif secim.
- Piyasa Onayi (Anti-Tuzak Filtresi):
    * Piyasa ile istatistik modeli ters dusuyorsa (ornegin piyasa orani modelin cok ustundeyse)
      tuzak kabul edilip elenir. Yalnizca hem istatistik hem canli Iddaa piyasasinin hemfikir
      oldugu yuksek ihtimalli secimler alinir.
- 1. Lig Odakli Havuz & Form/Volatilite Kilidi:
    * 2. lig surprizleri birincil havuzdan cikarildi (sadece hafta ici mac azsa yedek devreye girer).
    * Formu dusuk veya sezon/son-5 grafigi asiri dalgali takimlar elenir.
- Canli Yasal Iddaa / Nesine Oran Cekici (0 API-Football kredisi!) + 10 istek/dk hiz korumasi.
- Otomatik Dunun Karnesi: data/gecmis-karne.json dosyasina Saglam 1 ve Saglam 2 sonuclarini isler.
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
# KUPON BOYUTLARI (2 x 3 Saglam Kupon = 6 benzersiz mac)
# =============================================================================
SAFE1_COUPON_SIZE = 3
SAFE2_COUPON_SIZE = 3
SCORECARD_START_DATE = "2026-12-06"  # Bu tarihten onceki (or. 2026-12-05) kuponlar karneye islenmez

# Birincil Havuz: Yalnizca 1. Ligler & UEFA Avrupa Kupalari (Daha istikrarli, 2. lig tuzagi yok)
TIER1_LEAGUES = {
    203: 100,  # Turkiye Super Lig
    2: 99,     # UEFA Champions League
    3: 98,     # UEFA Europa League
    848: 96,   # UEFA Conference League
    39: 97,    # Premier League
    140: 97,   # La Liga
    135: 97,   # Serie A
    78: 97,    # Bundesliga
    61: 95,    # Ligue 1
    88: 93,    # Eredivisie
    94: 92,    # Liga Portugal
    144: 91,   # Belgian Pro League
    179: 89,   # Scottish Premiership
    218: 89,   # Austrian Bundesliga
    207: 89,   # Swiss Super League
    119: 88,   # Danish Superliga
    103: 88,   # Norwegian Eliteserien
    113: 87,   # Swedish Allsvenskan
    106: 86,   # Polish Ekstraklasa
    345: 86,   # Czech First League
    197: 87,   # Super League Greece
    210: 85,   # Croatia HNL
    283: 84,   # Romania Liga I
    286: 84,   # Serbia Super Liga
    71: 88,    # Brasileirao Serie A
    128: 88,   # Argentina Liga Profesional
    253: 87,   # USA MLS
    262: 86,   # Mexico Liga MX
    188: 86,   # Australia A-League
    98: 85,    # Japan J1 League
    292: 84,   # South Korea K-League 1
    13: 89,    # Copa Libertadores
}

# Yedek Havuz (Sadece hafta ici 1. lig maci cok azsa devreye girer)
FALLBACK_TIER2_LEAGUES = {
    40: 78,    # England Championship
    79: 77,    # Germany 2. Bundesliga
    136: 76,   # Italy Serie B
    141: 76,   # Spain La Liga 2
    62: 75,    # France Ligue 2
    204: 75,   # Turkiye 1. Lig
    45: 76,    # FA Cup
    143: 76,   # Copa del Rey
    137: 76,   # Coppa Italia
    81: 76,    # DFB Pokal
    206: 76,   # Turkiye Kupasi
}

PREFERRED_BOOKMAKERS = {8, 4, 6, 11, 1, 2, 3, 16, 32}

# Tarama ve Oran Sinirlari
DEFAULT_MAX_CANDIDATES = 42    # Tam 100 kotada en fazla 42 mac taranir
MAX_PER_LEAGUE_SCAN = 3
DEFAULT_MAX_ODDS_CHECK = 14
MAX_PER_LEAGUE_PICK = 2        # Toplam 6 macta ayni ligden en fazla 2 mac

# Yasal Bahis (Iddaa) Marj Kalibrasyonu
IDDAA_GLOBAL_MULTIPLIER = 0.91
IDDAA_MODEL_PAYOUT = 0.86
IDDAA_PAYOUT_FOR_IMPLIED = 0.87  # Yasal orandan piyasanin gercek olasiligini cikarmak icin

# Saglam Kupon Yasal Oran Bandi (Hem oynanabilir hem guvenli)
SAFE_MIN_ODDS = 1.15
SAFE_MAX_ODDS = 1.54
SAFE_SWEET_MIN = 1.20
SAFE_SWEET_MAX = 1.44

# Piyasa Uyum Kilidi (Anti-Tuzak):
# Modelimiz piyasanin ima ettigi olasiliktan 0.13'ten fazla iyimserse (piyasayla inatlasiyorsa) ELE!
MAX_MODEL_OVERCONFIDENCE = 0.13
MIN_MARKET_TRUE_PROB = 0.56    # Piyasa da en az %56 gercek olasilik veriyor olmali (Iddaa <= ~1.55)

# API-Football Kayan Pencere Hiz Limiti (10 istek/dk -> guvenli 9 istek / 63 sn)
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
                print(f"[API HATA] {endpoint} -> 429 Too Many Requests", file=sys.stderr)
                return []

            API_QUOTA["used_this_run"] += 1
            resp.raise_for_status()
            data = resp.json()
            errors = data.get("errors")
            if errors and (isinstance(errors, dict) and len(errors) > 0 or isinstance(errors, list) and len(errors) > 0):
                err_txt = str(errors).lower()
                if "rate limit" in err_txt and attempt < retries:
                    print("[429 BEKLEME] API rateLimit uyarisi, 63 sn bekleniyor...")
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
            if ts > 10**12:
                ts = ts // 1000
        except Exception:
            ts = 0

        markets_raw = ev.get("m") or ev.get("markets") or []
        odds = {}
        for m in markets_raw:
            if not isinstance(m, dict):
                continue
            mt = m.get("t")
            sov = str(m.get("sov") or "").replace(",", ".").strip()
            outs = m.get("o") or []
            if not outs:
                continue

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

            if mt == 1 and len(ordered_odds) == 3:
                o1 = by_name.get("1") or by_no.get("1") or ordered_odds[0][1]
                ox = by_name.get("0") or by_name.get("x") or by_no.get("2") or ordered_odds[1][1]
                o2 = by_name.get("2") or by_no.get("3") or ordered_odds[2][1]
                if o1 and ox and o2:
                    odds["ms1"], odds["msx"], odds["ms2"] = round(o1, 2), round(ox, 2), round(o2, 2)
            elif (mt == 2 or ("1-0" in by_name and "0-2" in by_name)) and len(ordered_odds) == 3:
                o1x = by_name.get("1-0") or by_name.get("1x") or by_no.get("1") or ordered_odds[0][1]
                ox2 = by_name.get("0-2") or by_name.get("x2") or by_no.get("3") or ordered_odds[2][1]
                if o1x:
                    odds["dc1x"] = round(o1x, 2)
                if ox2:
                    odds["dcx2"] = round(ox2, 2)
            elif len(ordered_odds) == 2 and (("var" in by_name and "yok" in by_name) or mt == 89):
                oy = by_name.get("var") or by_no.get("1") or ordered_odds[0][1]
                on = by_name.get("yok") or by_no.get("2") or ordered_odds[1][1]
                if oy:
                    odds["btts_yes"] = round(oy, 2)
                if on:
                    odds["btts_no"] = round(on, 2)
            elif len(ordered_odds) == 2 and ("alt" in by_name or "üst" in by_name or "ust" in by_name):
                o_alt = by_name.get("alt") or ordered_odds[0][1]
                o_ust = by_name.get("üst") or by_name.get("ust") or ordered_odds[1][1]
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
            parsed.append({"home": hn, "away": an, "ts": ts, "odds": odds, "src": "iddaa"})

    return parsed


def _parse_nesine_events(sg_obj):
    """bulten.nesine.com sg.EA listesini standart market sozlugune cevirir."""
    parsed = []
    if not isinstance(sg_obj, dict):
        return parsed
    ea = sg_obj.get("EA") or []
    for ev in ea:
        if not isinstance(ev, dict):
            continue
        if ev.get("TYPE") not in (1, "1", None):
            continue
        hn = ev.get("HN") or ""
        an = ev.get("AN") or ""
        if not hn or not an:
            continue

        ma = ev.get("MA") or []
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
    """Canli iddaa.com ve nesine.com bultenlerinden gercek yasal oranlari ceker (0 API-Football hakki)."""
    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36",
        "Accept": "application/json, text/plain, */*",
        "Accept-Language": "tr-TR,tr;q=0.9",
    }
    combined = []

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
        richness = min(0.05, len(item["odds"]) * 0.005)
        total_s = avg_s + richness
        if total_s > best_score and avg_s >= 0.62:
            best_score = total_s
            best_entry = item

    if best_entry:
        return dict(best_entry["odds"])
    return {}


def compute_dynamic_budget(remaining_after_fixtures, has_live_legal_odds=False):
    total_target = SAFE1_COUPON_SIZE + SAFE2_COUPON_SIZE
    if remaining_after_fixtures is None:
        return 26, (4 if has_live_legal_odds else 10), True

    usable = max(0, remaining_after_fixtures - 5)

    if has_live_legal_odds:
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
    """Onceki gunun sonuclarini tek istekte cekip data/gecmis-karne.json dosyasina isler."""
    history = []
    if os.path.exists(karne_path):
        try:
            with open(karne_path, "r", encoding="utf-8") as f:
                history = json.load(f)
            if not isinstance(history, list):
                history = []
        except Exception:
            history = []

    # Yalnizca SCORECARD_START_DATE (2026-12-06) ve sonrasi kayitlari karne havuzunda tut
    history = [e for e in history if isinstance(e, dict) and str(e.get("date") or "") >= SCORECARD_START_DATE]
    graded_dates = {entry.get("date") for entry in history}

    if os.path.exists(out_path):
        try:
            with open(out_path, "r", encoding="utf-8") as f:
                prev = json.load(f)
            prev_date = prev.get("date")
            prev_picks = prev.get("picks") or []
            if prev_date and prev_date < SCORECARD_START_DATE:
                print(f"[KARNE] {prev_date} baslangic tarihinden ({SCORECARD_START_DATE}) once oldugu icin karneye islenmedi.")
            elif prev_date and prev_date >= SCORECARD_START_DATE and prev_date < today_iso and prev_date not in graded_dates and prev_picks:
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
                                "mode": prev.get("mode") or "dual_safe",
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
                                grp = p.get("coupon_type") or "safe1"
                                # safe / safe1 -> 1. kupon (safe_won/total), value / safe2 -> 2. kupon (value_won/total)
                                if grp in ("safe", "safe1"):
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
                                    "odds": p.get("odds"),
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
                                print(f"[KARNE] {prev_date} sonuclari islendi: Kupon-1 {day_record['safe_won']}/{day_record['safe_total']} | Kupon-2 {day_record['value_won']}/{day_record['value_total']}")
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
        "mode": "dual_safe",
        "safe_won": sw,
        "safe_total": st,
        "value_won": vw,
        "value_total": vt,
        "safe1_won": sw,
        "safe1_total": st,
        "safe2_won": vw,
        "safe2_total": vt,
        "last_date": last_day.get("date"),
        "last_safe1": f"{last_day.get('safe_won', 0)}/{last_day.get('safe_total', 0)}",
        "last_safe2": f"{last_day.get('value_won', 0)}/{last_day.get('value_total', 0)}",
    }


def select_diverse_candidates(upcoming, today_iso, max_total=DEFAULT_MAX_CANDIDATES, max_per_league=MAX_PER_LEAGUE_SCAN):
    """
    Once yalnizca 1. Ligler & UEFA kupalarindan dengeli (round-robin) aday secer.
    Eger hafta ici 1. lig maci azsa (14'un altindaysa) yedek 2. ligleri ekler.
    """
    def _pick_from_pool(league_dict, limit_n, exclude_ids):
        by_league = defaultdict(list)
        for fx in upcoming:
            fid = (fx.get("fixture") or {}).get("id")
            lid = (fx.get("league") or {}).get("id")
            if fid and fid not in exclude_ids and lid in league_dict:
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

        sorted_lids = sorted(by_league.keys(), key=lambda lid: league_dict.get(lid, 0), reverse=True)
        chosen = []

        for round_idx in range(max_per_league):
            for lid in sorted_lids:
                if len(chosen) >= limit_n:
                    break
                if round_idx < len(by_league[lid]):
                    fx = by_league[lid][round_idx]
                    fid = (fx.get("fixture") or {}).get("id")
                    if fid and fid not in exclude_ids:
                        chosen.append(fx)
                        exclude_ids.add(fid)
            if len(chosen) >= limit_n:
                break

        if len(chosen) < limit_n:
            for lid in sorted_lids:
                for fx in by_league[lid]:
                    if len(chosen) >= limit_n:
                        break
                    fid = (fx.get("fixture") or {}).get("id")
                    if fid and fid not in exclude_ids:
                        chosen.append(fx)
                        exclude_ids.add(fid)
        return chosen

    used_ids = set()
    selected = _pick_from_pool(TIER1_LEAGUES, max_total, used_ids)

    # Sadece 1. lig havuzu yetersiz kaldiysa (or. sakin hafta ici gunlerde) yedek ligleri ekle
    if len(selected) < min(14, max_total):
        extra = _pick_from_pool(FALLBACK_TIER2_LEAGUES, max_total - len(selected), used_ids)
        selected.extend(extra)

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


def evaluate_fixture_safe_angles(fixture, pred_payload):
    """
    Tek bir mac icin YALNIZCA yuksek guvenli, form & istikrar kontrollu
    SAGLAM aday acilarini uretir (Surpriz/tuzak acilar uretilmez!).
    """
    fx = fixture.get("fixture", {})
    lg = fixture.get("league", {})
    tm = fixture.get("teams", {})

    home_name = tm.get("home", {}).get("name", "Ev Sahibi")
    away_name = tm.get("away", {}).get("name", "Deplasman")
    league_id = lg.get("id")
    league_name = lg.get("name", "Lig")
    country = lg.get("country", "")
    is_tier1 = league_id in TIER1_LEAGUES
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

    home_form_arr = translate_form(h_league.get("form"))
    away_form_arr = translate_form(a_league.get("form"))
    h_recent_losses = home_form_arr.count("M")
    a_recent_losses = away_form_arr.count("M")

    # Sezon ortalamasiyla son 5 mac arasi asiri dalgalanma kontrolu
    is_volatile = (
        abs(h_l5_gf - h_gf_home) > 1.15
        or abs(a_l5_gf - a_gf_away) > 1.15
        or abs(h_l5_ga - h_ga_home) > 1.15
        or abs(a_l5_ga - a_ga_away) > 1.15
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
        "is_tier1": is_tier1,
        "is_volatile": is_volatile,
        "kickoff": kickoff_time,
        "kickoff_ts": kickoff_ts,
        "home": home_name,
        "away": away_name,
        "metrics": {
            "xg_home": round(xg_home, 2),
            "xg_away": round(xg_away, 2),
            "home_form": home_form_arr,
            "away_form": away_form_arr,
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
    }

    tier_bonus = 3.0 if is_tier1 else -4.0
    vol_pen = -6.0 if is_volatile else 0.0

    def safe_sweet_bonus(prob_val):
        eo = estimate_fair_odd(prob_val)
        if SAFE_SWEET_MIN <= eo <= SAFE_SWEET_MAX:
            return 7.0
        if SAFE_MIN_ODDS <= eo < SAFE_SWEET_MIN or SAFE_SWEET_MAX < eo <= SAFE_MAX_ODDS:
            return 2.5
        if eo < SAFE_MIN_ODDS:
            return -10.0
        return 0.0

    # 1) 3.5 Alt: Kapali, kontrollu maclar (iki takim da son 5'te asiri gollu degil)
    if poiss["under35"] >= 0.76 and total_xg <= 2.38 and h_l5_gf <= 2.2 and a_l5_gf <= 2.2:
        h2h_b = 3.0 if (h2h_count >= 3 and h2h_under35 >= 3) else 0.0
        base_info["safe_angles"].append({
            "pick": "3.5 Alt", "pick_key": "under35",
            "prob": poiss["under35"],
            "est_odds": estimate_fair_odd(poiss["under35"]),
            "pre_score": round(poiss["under35"] * 100 + h2h_b + safe_sweet_bonus(poiss["under35"]) + tier_bonus + vol_pen + 2.5, 2),
        })

    # 2) 1.5 Ust: Tempolu maclar (iki olu formlu takimi engelle!)
    if (
        poiss["over15"] >= 0.74
        and total_xg >= 2.45
        and max(h_form_pct, a_form_pct) >= 40
        and (h_l5_gf + a_l5_gf) >= 2.1
    ):
        h2h_b = 2.5 if (h2h_count >= 3 and h2h_over25 >= 2) else 0.0
        base_info["safe_angles"].append({
            "pick": "1.5 Üst", "pick_key": "over15",
            "prob": poiss["over15"],
            "est_odds": estimate_fair_odd(poiss["over15"]),
            "pre_score": round(poiss["over15"] * 100 + h2h_b + safe_sweet_bonus(poiss["over15"]) + tier_bonus + vol_pen + 2.0, 2),
        })

    # 3) 2.5 Alt: Cok dusuk gol beklentili ve savunmasi diri maclar
    if poiss["under25"] >= 0.66 and total_xg <= 2.00 and h_def_pct >= 45 and a_def_pct >= 45:
        h2h_b = 3.0 if (h2h_count >= 3 and h2h_over25 <= 1) else 0.0
        base_info["safe_angles"].append({
            "pick": "2.5 Alt", "pick_key": "under25",
            "prob": poiss["under25"],
            "est_odds": estimate_fair_odd(poiss["under25"]),
            "pre_score": round(poiss["under25"] * 100 + h2h_b + safe_sweet_bonus(poiss["under25"]) + tier_bonus + vol_pen + 1.5, 2),
        })

    # 4) 1X Cifte Sans: Evinde saglam, son 5'te cok dususte olmayan takim (form >= 50, max 2 maglubiyet)
    if 0.68 <= poiss["dc1x"] <= 0.86 and h_form_pct >= 50 and h_recent_losses <= 2:
        form_b = 3.0 if h_form_pct >= a_form_pct + 10 else 0.0
        base_info["safe_angles"].append({
            "pick": "1X Çifte Şans", "pick_key": "dc1x",
            "prob": poiss["dc1x"],
            "est_odds": estimate_fair_odd(poiss["dc1x"]),
            "pre_score": round(poiss["dc1x"] * 100 + form_b + safe_sweet_bonus(poiss["dc1x"]) + tier_bonus + vol_pen + 1.5, 2),
        })

    # 5) X2 Cifte Sans: Deplasmanda formda takim (form >= 55, rakibinden dusuk formda degil, max 1 maglubiyet)
    if 0.68 <= poiss["dcx2"] <= 0.86 and a_form_pct >= 55 and a_form_pct >= h_form_pct and a_recent_losses <= 1:
        form_b = 3.0 if a_form_pct >= h_form_pct + 15 else 0.0
        base_info["safe_angles"].append({
            "pick": "X2 Çifte Şans", "pick_key": "dcx2",
            "prob": poiss["dcx2"],
            "est_odds": estimate_fair_odd(poiss["dcx2"]),
            "pre_score": round(poiss["dcx2"] * 100 + form_b + safe_sweet_bonus(poiss["dcx2"]) + tier_bonus + vol_pen + 1.5, 2),
        })

    # 6) Net MS 1 / MS 2: Gercekten baskin, yuksek formlu favori
    if 0.63 <= poiss["ms1"] <= 0.80 and h_form_pct >= 65 and h_recent_losses <= 1:
        base_info["safe_angles"].append({
            "pick": "MS 1", "pick_key": "ms1",
            "prob": poiss["ms1"],
            "est_odds": estimate_fair_odd(poiss["ms1"]),
            "pre_score": round(poiss["ms1"] * 100 + safe_sweet_bonus(poiss["ms1"]) + tier_bonus + vol_pen + 3.0, 2),
        })
    if 0.63 <= poiss["ms2"] <= 0.80 and a_form_pct >= 65 and a_recent_losses <= 1:
        base_info["safe_angles"].append({
            "pick": "MS 2", "pick_key": "ms2",
            "prob": poiss["ms2"],
            "est_odds": estimate_fair_odd(poiss["ms2"]),
            "pre_score": round(poiss["ms2"] * 100 + safe_sweet_bonus(poiss["ms2"]) + tier_bonus + vol_pen + 3.0, 2),
        })

    base_info["safe_angles"].sort(key=lambda x: x["pre_score"], reverse=True)
    if not base_info["safe_angles"]:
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


def score_safe_angle_with_market(angle, market_odds_dict, match_info, is_live_iddaa=False):
    """
    PIYASA ONAYLI (Anti-Contrarian) PUANLAMA:
    - Piyasa ile model arasinda buyuk celiski varsa (piyasa bu secime guvenmiyorsa) tuzak deyip eler.
    - Hem modelin hem canli Iddaa piyasasinin hemfikir oldugu yuksek olasilikli secimleri one cikarir.
    """
    pk = angle["pick_key"]
    real_odd = market_odds_dict.get(pk)
    if real_odd is not None:
        odd = real_odd
        src = "piyasa"
    else:
        odd = angle["est_odds"]
        src = "model"

    if odd < SAFE_MIN_ODDS or odd > SAFE_MAX_ODDS:
        return None

    model_prob = angle["prob"]

    if src == "piyasa":
        # Yasal Iddaa (~%87 payout) oranindan piyasanin gercek olasilik tahminini cikar
        market_prob = min(0.95, IDDAA_PAYOUT_FOR_IMPLIED / odd)

        # ANTI-TUZAK KILIDI:
        # 1) Piyasa bu secime en az %56 gercek ihtimal vermiyorsa alma!
        if market_prob < MIN_MARKET_TRUE_PROB:
            return None
        # 2) Bizim model piyasadan 0.13'ten fazla iyimserse (piyasayla inatlasiyorsa) TUZAKTIR -> ELE!
        if (model_prob - market_prob) > MAX_MODEL_OVERCONFIDENCE:
            return None

        # Uzlasilmis gercek guven (Piyasa %55 + Model %45 agirlik)
        consensus_prob = (0.55 * market_prob) + (0.45 * model_prob)
        # Piyasa ile model ne kadar yakinsa o kadar yuksek uyum bonusu
        gap = abs(model_prob - market_prob)
        agreement_bonus = max(0.0, 6.0 - (gap * 45.0))
        live_bonus = 5.0 if is_live_iddaa else 2.5
    else:
        consensus_prob = model_prob * 0.94  # Piyasa onayi yoksa hafif muhafazakar olcek
        agreement_bonus = 0.0
        live_bonus = -5.0  # Gercek piyasa oranli maclar her zaman oncelikli

    sweet_bonus = 5.0 if (SAFE_SWEET_MIN <= odd <= SAFE_SWEET_MAX) else 0.0
    tier_bonus = 3.0 if match_info.get("is_tier1") else -4.0
    vol_pen = -5.0 if match_info.get("is_volatile") else 0.0

    confidence = int(round(min(89, max(62, consensus_prob * 100.0))))
    final_score = round((consensus_prob * 100.0) + agreement_bonus + live_bonus + sweet_bonus + tier_bonus + vol_pen, 2)

    out = dict(angle)
    out["odds"] = odd
    out["odds_source"] = src
    out["consensus_prob"] = round(consensus_prob, 3)
    out["confidence"] = confidence
    out["final_score"] = final_score
    return out


def build_final_pick(match_info, angle, market_odds_dict):
    conf = angle["confidence"]
    risk = "Çok Sağlam" if conf >= 76 else "Düşük Risk"

    metrics_copy = dict(match_info["metrics"])
    if market_odds_dict.get("under35"):
        metrics_copy["odd_under35"] = market_odds_dict["under35"]

    return {
        "fixture_id": match_info["fixture_id"],
        "league_id": match_info["league_id"],
        "league": match_info["league"],
        "is_tier1": match_info.get("is_tier1", True),
        "is_volatile": match_info.get("is_volatile", False),
        "kickoff": match_info["kickoff"],
        "home": match_info["home"],
        "away": match_info["away"],
        "coupon_type": "safe1",
        "pick": angle["pick"],
        "pick_key": angle["pick_key"],
        "confidence": conf,
        "risk": risk,
        "odds": angle["odds"],
        "odds_source": angle["odds_source"],
        "score_rank": angle["final_score"],
        "metrics": metrics_copy,
        "injuries": [],
        "analysis": "",
    }


def select_two_safe_coupons(safe_pool):
    """
    Tum piyasa onayli saglam adaylardan 2 ayri 3'er maclik kupon (SAĞLAM 1 + SAĞLAM 2) kurar:
    - Iki kuponda kesinlikle ayni mac yer almaz.
    - SAĞLAM 1: En yuksek uzlasi puani + sifir volatilite + 1. lig oncelikli ilk 3 mac.
    - SAĞLAM 2: Kalan en guvenilir, cesitli lig ve marketlerden sonraki 3 mac.
    """
    pool_sorted = sorted(safe_pool, key=lambda x: x["score_rank"], reverse=True)
    used_fids = set()
    global_league_counts = defaultdict(int)

    def pick_coupon(target_n, coupon_tag, strict_no_volatile=False):
        chosen = []
        local_leagues = defaultdict(int)
        market_counts = defaultdict(int)

        # 1. Gecis: Kati lig (kupon ici max 1) + market cesitliligi + (Saglam 1 icin sifir volatilite)
        for item in pool_sorted:
            if len(chosen) >= target_n:
                break
            fid = item["fixture_id"]
            lid = item["league_id"]
            pk = item["pick_key"]
            if fid in used_fids:
                continue
            if strict_no_volatile and item.get("is_volatile"):
                continue
            if local_leagues[lid] >= 1 or global_league_counts[lid] >= MAX_PER_LEAGUE_PICK:
                continue
            if market_counts[pk] >= 2:
                continue
            copy_item = dict(item)
            copy_item["coupon_type"] = coupon_tag
            chosen.append(copy_item)
            used_fids.add(fid)
            local_leagues[lid] += 1
            global_league_counts[lid] += 1
            market_counts[pk] += 1

        # 2. Gecis: Eksik kaldiysa volatilite/market kisitini esnet (ayni mac asla alinmaz)
        if len(chosen) < target_n:
            for item in pool_sorted:
                if len(chosen) >= target_n:
                    break
                fid = item["fixture_id"]
                if fid in used_fids:
                    continue
                copy_item = dict(item)
                copy_item["coupon_type"] = coupon_tag
                chosen.append(copy_item)
                used_fids.add(fid)
                global_league_counts[item["league_id"]] += 1

        return chosen

    safe1 = pick_coupon(SAFE1_COUPON_SIZE, "safe1", strict_no_volatile=True)
    safe2 = pick_coupon(SAFE2_COUPON_SIZE, "safe2", strict_no_volatile=False)
    return safe1, safe2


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
        parts.append(f"Savunma dengesi yüksek eşleşme: toplam {total_xg} xG ve %{m['prob_under25']} 2.5 Alt (3.5 Alt %{m['prob_under35']}) öne çıkıyor.")
    elif pk == "over15":
        parts.append(f"Hücum üretimi istikrarlı maç: toplam {total_xg} xG ({m['xg_home']} - {m['xg_away']}), 1.5 Üst olasılığı %{m['prob_over15']}.")
    else:
        parts.append(f"Son 5 maç formu %{m['home_form_pct']} - %{m['away_form_pct']} ve 1-X-2 dağılımı %{m['prob_ms1']}/%{m['prob_msx']}/%{m['prob_ms2']}; hem model hem yasal piyasa '{p['pick']}' (@{p['odds']}) yönünde hemfikir.")

    if m["h2h_avg_goals"] is not None and m["h2h_count"] >= 3:
        parts.append(f"Son {m['h2h_count']} karşılaşmada maç başı {m['h2h_avg_goals']} gol ortalaması görüldü.")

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
            "coupon": "Sağlam 1" if p["coupon_type"] == "safe1" else "Sağlam 2",
            "match": f"{p['home']} - {p['away']}",
            "league": p["league"],
            "pick": p["pick"],
            "odds": p["odds"],
            "confidence": p["confidence"],
            "metrics": p["metrics"],
            "injuries": p["injuries"],
        })

    prompt = (
        f"Aşağıdaki {len(picks)} futbol maçının (Sağlam 1 ve Sağlam 2 kuponları) istatistiklerine bakarak her maç için "
        "EN FAZLA 2-3 kısa cümlelik, sade, tamamen verilere dayalı Türkçe taktik analiz yaz. "
        "EV veya teknik bahis jargonu kullanma; kesin kazanır veya banko gibi ifadeler yazma. "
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

    print(f"[BASLADI] {today_iso} ({now_tr.strftime('%H:%M')} TR) 2x3 Saglam Kupon Motoru v7 (Piyasa Onayli + Canli Iddaa)...")

    # 1. Canli Iddaa & Nesine yasal bulteni (0 API-Football kredisi!)
    legal_bulten = fetch_turkish_legal_bulten()
    has_live_legal = len(legal_bulten) > 0

    # 2. Gunun fiksturu (1 API-Football istegi)
    fixtures = api_get("/fixtures", {"date": today_iso, "timezone": "Europe/Istanbul"}, api_key)
    if not fixtures:
        print("[UYARI] API-Football'dan fikstur donmedi. Mevcut dosya korunuyor.", file=sys.stderr)
        return

    # 3. Dunun sonuclarini tek istekte karnele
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
    print(f"[BILGI] {len(upcoming)} uygun mac bulundu. {len(scanned_leagues)} 1. Lig/Avrupa liginden {len(candidates)} mac taraniyor...")

    # 4. Adaylar icin /predictions cek (dakikalik 10 istek limiti korumali!)
    evaluated = {}
    safe_pre = []
    min_reserve = max_fallback_odds + (SAFE1_COUPON_SIZE + SAFE2_COUPON_SIZE if fetch_injuries else 0) + 3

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
        info = evaluate_fixture_safe_angles(fx, pred_list[0])
        if info is not None:
            evaluated[fid] = info
            safe_pre.append((info["safe_angles"][0]["pre_score"], fid))

    # 5. Canli Iddaa/Nesine piyasa onayiyla (anti-tuzak filtresiyle) puanla
    safe_pre.sort(key=lambda x: x[0], reverse=True)
    safe_pool = []
    live_matched_count = 0
    fallback_odds_used = 0
    rejected_trap_count = 0

    for _, fid in safe_pre:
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
            sc = score_safe_angle_with_market(ang, m_odds, info, is_live_iddaa=is_live)
            if sc and (best_safe is None or sc["final_score"] > best_safe["final_score"]):
                best_safe = sc
        if best_safe:
            safe_pool.append(build_final_pick(info, best_safe, m_odds))
        else:
            rejected_trap_count += 1

    print(f"[PIYASA ONAY OZET] {len(evaluated)} aday | {live_matched_count} canli Iddaa eslesmesi | {len(safe_pool)} onayli saglam | {rejected_trap_count} tuzak/uyumsuz elendi")

    # 6. 2 ayri 3'er maclik Saglam Kupon sec
    safe1_picks, safe2_picks = select_two_safe_coupons(safe_pool)
    all_picks = safe1_picks + safe2_picks

    if not all_picks:
        print("[UYARI] Piyasa onayli saglam kriterleri saglayan mac bulunamadi. Mevcut dosya korunuyor.", file=sys.stderr)
        return

    # 7. Secilen 6 mac icin sakatlik + analiz
    for pick in all_picks:
        if fetch_injuries and (API_QUOTA["remaining"] is None or API_QUOTA["remaining"] > 3):
            inj = api_get("/injuries", {"fixture": pick["fixture_id"]}, api_key)
            enrich_injuries(pick, inj)
        pick["analysis"] = build_rule_based_turkish_analysis(pick)
        # Ic yardimci bayraklari temizle
        pick.pop("is_tier1", None)
        pick.pop("is_volatile", None)
        u35_txt = f" | 3.5 Alt @{pick['metrics'].get('odd_under35')}" if pick["metrics"].get("odd_under35") else ""
        print(f"[SECILDI] [{pick['coupon_type'].upper():5s}] {pick['home']} - {pick['away']} ({pick['league']}) | {pick['pick']} @{pick['odds']} ({pick['odds_source']}) | Uzlasma %{pick['confidence']}{u35_txt}")

    maybe_polish_with_gemini(all_picks, gemini_key)

    safe1_total_odds = calc_total_odds(safe1_picks)
    safe2_total_odds = calc_total_odds(safe2_picks)
    odds_tag = "Canlı İddaa • Piyasa Onaylı" if live_matched_count > 0 else "Yasal Oran • Piyasa Onaylı"

    output = {
        "date": today_iso,
        "updated_at": now_tr.strftime("%d.%m.%Y %H:%M"),
        "mode": "dual_safe",
        "engine": f"2×3 Sağlam Motor ({odds_tag} | {scanned_actual} Maç / {len(scanned_leagues)} Lig)" + (" + Gemini AI" if gemini_key else ""),
        "scanned_matches": scanned_actual,
        "scorecard": scorecard,
        # Eski arayuzle de uyumlu kalmasi icin 'safe' (Saglam 1) ve 'value' (Saglam 2) anahtarlari korunur
        "coupons": {
            "safe": {
                "title": "SAĞLAM 1",
                "subtitle": "En yüksek piyasa & istatistik uzlaşısına sahip 3 ana seçim",
                "total_odds": safe1_total_odds,
                "picks": safe1_picks,
            },
            "value": {
                "title": "SAĞLAM 2",
                "subtitle": "Farklı maçlardan oluşan 3 alternatif sağlam seçim",
                "total_odds": safe2_total_odds,
                "picks": safe2_picks,
            },
        },
        "picks": all_picks,
    }

    os.makedirs("data", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(output, f, ensure_ascii=False, indent=2)

    print(
        f"[TAMAMLANDI] Saglam 1: {len(safe1_picks)} mac (@{safe1_total_odds}) | "
        f"Saglam 2: {len(safe2_picks)} mac (@{safe2_total_odds}) | "
        f"Harcanan API: {API_QUOTA['used_this_run']} | Kalan: {API_QUOTA['remaining']}"
    )


if __name__ == "__main__":
    run_pipeline()
