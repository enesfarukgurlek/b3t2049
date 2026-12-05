#!/usr/bin/env python3
"""
KUPON-2049 // Gunluk 6 Mac Analiz Botu (v3)
Duzeltmeler:
- Tum bahis sirketleri taranir ve medyan piyasa orani alinir (yalnizca ilk 4 sirket degil).
- Cifte Sans (1X / X2) orani her zaman MS 1 / MS 2 oranindan kucuk olacak sekilde dogrulanir;
  eger bahis sirketi Cifte Sans marketini ayri vermediyse gercek 1-X-2 piyasa oranlarindan
  birebir matematiksel Cifte Sans orani turetilir (asla yener orani yazmaz).
- Zamanlanmis yedek calisma korumasi: 10:17 taramasi basarili olduysa 10:47 yedegi API harcamadan cikar.
- API kotasi/hatasi durumunda gunun mevcut verisi bos listeyle ezilmez.
- Gunluk API butcesi: ~31 istek (18 aday + 6 mac detayi).
"""

import os
import sys
import json
import math
import time
import statistics
from collections import defaultdict
from datetime import datetime, timezone, timedelta
import requests

API_BASE = "https://v3.football.api-sports.io"
TR_TZ = timezone(timedelta(hours=3))

# Oncelikli ligler (API-Football League ID -> Oncelik Puani)
PRIORITY_LEAGUES = {
    203: 100,  # Turkiye Super Lig
    2: 99,     # UEFA Champions League
    3: 98,     # UEFA Europa League
    848: 96,   # UEFA Conference League
    39: 95,    # Premier League
    140: 95,   # La Liga
    135: 95,   # Serie A
    78: 95,    # Bundesliga
    61: 93,    # Ligue 1
    88: 90,    # Eredivisie
    94: 89,    # Liga Portugal
    144: 87,   # Belgian Pro League
    204: 86,   # Turkiye 1. Lig
    40: 85,    # Championship
    179: 84,   # Scottish Premiership
    197: 83,   # Super League Greece
    218: 82,   # Austrian Bundesliga
    207: 81,   # Swiss Super League
    71: 80,    # Brasileirao Serie A
    128: 79,   # Argentina Liga Profesional
    253: 78,   # MLS
    45: 85,    # FA Cup
    143: 85,   # Copa del Rey
    137: 85,   # Coppa Italia
    81: 85,    # DFB Pokal
    206: 86,   # Turkiye Kupasi
}

# Guvenilir buyuk bahis sirketleri (API-Football Bookmaker ID)
PREFERRED_BOOKMAKERS = {8, 4, 6, 11, 1, 2, 3, 16, 32}  # Bet365, Pinnacle, Bwin, 1xBet, 10Bet, Marathonbet, Betfair, Unibet, Betano

MAX_CANDIDATES = 18       # Tum liglerden dengeli en fazla 18 aday (~31 toplam API istegi/calisma)
MAX_PER_LEAGUE_SCAN = 3   # Tek bir lig tum aday kotasini doldurmasin
TOP_PICKS_COUNT = 6       # Gunluk onerilecek maksimum mac sayisi
MIN_CONFIDENCE = 70       # %70 altindaki hicbir mac onerilmez
MAX_PER_LEAGUE_PICK = 2   # Son listede ayni ligden en fazla 2 mac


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
    """
    Zamanlanmis (schedule) yedek tetikleme icin kontrol:
    Eger bugun saat 09:30 TR veya sonrasinda zaten basarili bir tarama yapilip
    picks yazildiysa, yedek cron bosuna API harcamaz.
    """
    if not os.path.exists(out_path):
        return False
    try:
        with open(out_path, "r", encoding="utf-8") as f:
            prev = json.load(f)
        if prev.get("date") != today_iso:
            return False
        if not prev.get("picks"):
            return False
        upd = str(prev.get("updated_at") or "").strip()
        # Format: "DD.MM.YYYY HH:MM"
        if " " in upd:
            hhmm = upd.split(" ")[-1]
            hh, mm = [int(x) for x in hhmm.split(":")[:2]]
            if hh > 9 or (hh == 9 and mm >= 30):
                return True
    except Exception:
        return False
    return False


def api_get(endpoint, params, api_key):
    headers = {"x-apisports-key": api_key}
    url = f"{API_BASE}{endpoint}"
    try:
        resp = requests.get(url, headers=headers, params=params, timeout=20)
        resp.raise_for_status()
        data = resp.json()
        errors = data.get("errors")
        if errors and (isinstance(errors, dict) and len(errors) > 0 or isinstance(errors, list) and len(errors) > 0):
            print(f"[API UYARI] {endpoint} -> {errors}", file=sys.stderr)
            return []
        return data.get("response", [])
    except Exception as e:
        print(f"[API HATA] {endpoint} -> {e}", file=sys.stderr)
        return []


def select_diverse_candidates(upcoming, max_total=MAX_CANDIDATES, max_per_league=MAX_PER_LEAGUE_SCAN):
    """Oncelikli liglerden sirayla (round-robin) aday secerek lig cesitliligi saglar."""
    by_league = defaultdict(list)
    for fx in upcoming:
        lid = (fx.get("league") or {}).get("id")
        if lid in PRIORITY_LEAGUES:
            by_league[lid].append(fx)

    for lid in by_league:
        by_league[lid].sort(key=lambda f: (f.get("fixture") or {}).get("timestamp") or 0)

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
    """0..6 gol matrisiyle MS, Cifte Sans, 1.5/2.5 Ust-Alt ve KG Var olasiliklari."""
    lam_h = max(0.25, min(3.8, lam_home))
    lam_a = max(0.20, min(3.6, lam_away))

    p_home = 0.0
    p_draw = 0.0
    p_away = 0.0
    p_over15 = 0.0
    p_over25 = 0.0
    p_btts = 0.0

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
        "btts_yes": p_btts,
        "btts_no": max(0.0, 1.0 - p_btts),
    }


def translate_form(form_str):
    """W/D/L -> G/B/M (son 5 mac)."""
    if not form_str:
        return []
    mp = {"W": "G", "D": "B", "L": "M"}
    chars = [mp[c] for c in str(form_str).upper() if c in mp]
    return chars[-5:]


def analyze_fixture(fixture, pred_payload):
    """Tek bir mac icin kritik bilesenleri skorlar; MIN_CONFIDENCE altindaysa None dondurur."""
    fx = fixture.get("fixture", {})
    lg = fixture.get("league", {})
    tm = fixture.get("teams", {})

    home_name = tm.get("home", {}).get("name", "Ev Sahibi")
    away_name = tm.get("away", {}).get("name", "Deplasman")
    league_id = lg.get("id")
    league_name = lg.get("name", "Lig")
    country = lg.get("country", "")
    kickoff_iso = fx.get("date", "")
    kickoff_time = "--:--"
    try:
        dt = datetime.fromisoformat(kickoff_iso.replace("Z", "+00:00")).astimezone(TR_TZ)
        kickoff_time = dt.strftime("%H:%M")
    except Exception:
        pass

    teams_data = pred_payload.get("teams", {})
    h_data = teams_data.get("home", {})
    a_data = teams_data.get("away", {})
    preds = pred_payload.get("predictions", {})
    h2h_list = pred_payload.get("h2h", []) or []

    # 1. Ev / Deplasman gol ortalamalari
    h_league = h_data.get("league", {}) or {}
    a_league = a_data.get("league", {}) or {}

    h_gf_home = safe_float(((h_league.get("goals") or {}).get("for") or {}).get("average", {}).get("home"), 1.35)
    h_ga_home = safe_float(((h_league.get("goals") or {}).get("against") or {}).get("average", {}).get("home"), 1.10)
    a_gf_away = safe_float(((a_league.get("goals") or {}).get("for") or {}).get("average", {}).get("away"), 1.15)
    a_ga_away = safe_float(((a_league.get("goals") or {}).get("against") or {}).get("average", {}).get("away"), 1.35)

    # 2. Son 5 mac momentumu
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

    # 3. Agirlikli Beklenen Gol (xG)
    xg_home = (0.55 * ((h_gf_home + a_ga_away) / 2.0) + 0.45 * ((h_l5_gf + a_l5_ga) / 2.0)) * 1.04
    xg_away = (0.55 * ((a_gf_away + h_ga_home) / 2.0) + 0.45 * ((a_l5_gf + h_l5_ga) / 2.0)) * 0.97

    form_edge = max(-0.08, min(0.08, (h_form_pct - a_form_pct) / 600.0))
    xg_home = max(0.30, xg_home * (1.0 + form_edge))
    xg_away = max(0.25, xg_away * (1.0 - form_edge))

    # 4. Poisson market olasiliklari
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

    # 5. H2H analizi (son 5 karsilasma)
    h2h_recent = h2h_list[:5]
    h2h_over25 = 0
    h2h_btts = 0
    h2h_total_goals = 0
    for m in h2h_recent:
        g = m.get("goals") or {}
        gh = g.get("home")
        ga = g.get("away")
        if isinstance(gh, int) and isinstance(ga, int):
            h2h_total_goals += (gh + ga)
            if gh + ga >= 3:
                h2h_over25 += 1
            if gh >= 1 and ga >= 1:
                h2h_btts += 1
    h2h_count = len(h2h_recent)
    h2h_avg_goals = round(h2h_total_goals / h2h_count, 2) if h2h_count > 0 else None

    # 6. Iki kademeli yuksek guven secimi (Yalnizca MIN_CONFIDENCE ve uzeri gecer!)
    tier1 = [
        ("MS 1", "ms1", poiss["ms1"], 1.04 if (h_form_pct - a_form_pct) >= 15 else 1.00),
        ("MS 2", "ms2", poiss["ms2"], 1.04 if (a_form_pct - h_form_pct) >= 15 else 1.00),
        ("2.5 Üst", "over25", poiss["over25"], 1.03 if (h2h_count >= 3 and h2h_over25 >= 3) else 1.00),
        ("2.5 Alt", "under25", poiss["under25"], 1.02 if (h2h_count >= 3 and h2h_over25 <= 1) else 1.00),
        ("KG Var", "btts_yes", poiss["btts_yes"], 1.03 if (h2h_count >= 3 and h2h_btts >= 3) else 1.00),
    ]
    tier2 = [
        ("1X Çifte Şans", "dc1x", poiss["dc1x"], 1.00),
        ("X2 Çifte Şans", "dcx2", poiss["dcx2"], 1.00),
        ("1.5 Üst", "over15", poiss["over15"], 0.97),
    ]

    best_pick = None
    best_score = -1.0

    for label, key, prob, boost in tier1:
        conf_int = int(round(min(90, prob * 100)))
        if conf_int < MIN_CONFIDENCE:
            continue
        score = (prob * boost) + 0.15
        if score > best_score:
            best_score = score
            best_pick = (label, key, prob, conf_int)

    if not best_pick:
        for label, key, prob, boost in tier2:
            conf_int = int(round(min(90, prob * 100)))
            if conf_int < MIN_CONFIDENCE:
                continue
            score = prob * boost
            if score > best_score:
                best_score = score
                best_pick = (label, key, prob, conf_int)

    if not best_pick:
        return None

    pick_label, pick_key, pick_prob, confidence = best_pick

    if confidence >= 78:
        risk = "Düşük Risk"
    elif confidence >= 72:
        risk = "Güvenli / Dengeli"
    else:
        risk = "Orta Risk"

    # Yedek model orani (piyasa orani bulunamazsa kullanilir)
    min_floor = 1.04 if pick_key in ("dc1x", "dcx2", "over15") else 1.12
    fair_odds = round(max(min_floor, (1.0 / max(0.15, pick_prob)) * 0.94), 2)

    home_form_arr = translate_form(h_league.get("form"))
    away_form_arr = translate_form(a_league.get("form"))

    return {
        "fixture_id": fx.get("id"),
        "league_id": league_id,
        "league": f"{league_name}" + (f" ({country})" if country and country != "World" else ""),
        "league_priority": PRIORITY_LEAGUES.get(league_id, 40),
        "kickoff": kickoff_time,
        "home": home_name,
        "away": away_name,
        "pick": pick_label,
        "pick_key": pick_key,
        "confidence": confidence,
        "risk": risk,
        "odds": fair_odds,
        "odds_source": "model",
        "score_rank": round(best_score * 100, 2),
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
            "prob_btts": int(round(poiss["btts_yes"] * 100)),
            "h2h_avg_goals": h2h_avg_goals,
            "h2h_count": h2h_count,
            "home_goals_avg": round(h_gf_home, 2),
            "away_goals_avg": round(a_gf_away, 2),
        },
        "injuries": [],
        "analysis": "",
    }


def _collect_market_odds(bookmakers, bet_id, exact_bet_name, accepted_values):
    """Tum bahis sirketlerinden ilgili marketin medyan oranini toplar (buyuk sirketler oncelikli)."""
    pref_vals = []
    all_vals = []
    accepted_lower = {v.lower() for v in accepted_values}
    target_name = exact_bet_name.lower()

    for bm in bookmakers:
        bm_id = bm.get("id")
        for bet in bm.get("bets", []):
            b_id = bet.get("id")
            b_name = str(bet.get("name") or "").strip().lower()
            # Ilk yari / ikinci yari marketleriyle karismamasi icin exact name veya exact id kontrolu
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


def enrich_market_odds(pick_obj, odds_resp):
    """
    API-Football /odds yanitindan tum bahis sirketlerini tarayarak secilen marketin
    gercek medyan oranini ceker.
    Cifte Sans (1X/X2) icin:
      1) Dogrudan bet ID 12 (Double Chance) oranini arar.
      2) Bulamazsa gercek Match Winner (1-X-2) oranlarindan birebir Cifte Sans oranini hesaplar.
      3) Her durumda 1X < MS1 ve X2 < MS2 matematiksel tutarlilik kontrolu yapar.
    """
    if not odds_resp or not isinstance(odds_resp, list):
        return

    bookmakers = []
    for entry in odds_resp:
        bookmakers.extend(entry.get("bookmakers") or [])
    if not bookmakers:
        return

    # 1-X-2 gercek piyasa oranlarini her zaman cek (hem MS hem de Cifte Sans dogrulamasi icin)
    odd_ms1 = _collect_market_odds(bookmakers, 1, "Match Winner", {"Home", "1"})
    odd_msx = _collect_market_odds(bookmakers, 1, "Match Winner", {"Draw", "X"})
    odd_ms2 = _collect_market_odds(bookmakers, 1, "Match Winner", {"Away", "2"})

    pk = pick_obj["pick_key"]
    direct_odd = None

    if pk == "ms1":
        direct_odd = odd_ms1
    elif pk == "ms2":
        direct_odd = odd_ms2
    elif pk == "dc1x":
        direct_odd = _collect_market_odds(bookmakers, 12, "Double Chance", {"Home/Draw", "1X", "Home or Draw"})
        # Eger bahis sirketlerinde ayri 1X acilmadiysa veya MS1'den buyuk/esit hatali veri geldiyse 1-X-2'den turet
        if odd_ms1 and odd_msx:
            derived_1x = round(max(1.02, (1.0 / ((1.0 / odd_ms1) + (1.0 / odd_msx))) * 0.99), 2)
            if direct_odd is None or direct_odd >= odd_ms1:
                direct_odd = derived_1x
    elif pk == "dcx2":
        direct_odd = _collect_market_odds(bookmakers, 12, "Double Chance", {"Draw/Away", "X2", "Draw or Away"})
        if odd_ms2 and odd_msx:
            derived_x2 = round(max(1.02, (1.0 / ((1.0 / odd_ms2) + (1.0 / odd_msx))) * 0.99), 2)
            if direct_odd is None or direct_odd >= odd_ms2:
                direct_odd = derived_x2
    elif pk == "over15":
        direct_odd = _collect_market_odds(bookmakers, 5, "Goals Over/Under", {"Over 1.5"})
    elif pk == "over25":
        direct_odd = _collect_market_odds(bookmakers, 5, "Goals Over/Under", {"Over 2.5"})
    elif pk == "under25":
        direct_odd = _collect_market_odds(bookmakers, 5, "Goals Over/Under", {"Under 2.5"})
    elif pk == "btts_yes":
        direct_odd = _collect_market_odds(bookmakers, 8, "Both Teams Score", {"Yes"})

    if direct_odd is not None and direct_odd >= 1.02:
        pick_obj["odds"] = direct_odd
        pick_obj["odds_source"] = "piyasa"
        print(f"[ORAN] {pick_obj['home']} - {pick_obj['away']} | {pick_obj['pick']} -> @{direct_odd} (piyasa | MS: {odd_ms1}/{odd_msx}/{odd_ms2})")
    else:
        print(f"[ORAN] {pick_obj['home']} - {pick_obj['away']} | {pick_obj['pick']} -> @{pick_obj['odds']} (model yedek)")


def enrich_injuries(pick_obj, inj_resp):
    """Eksik / sakat oyunculari en fazla 4 isimle ozetler."""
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
    """Gemini anahtari yoksa veriye dayali temiz Turkce taktik ozet uretir."""
    m = p["metrics"]
    home, away = p["home"], p["away"]
    parts = []

    if m["home_form_pct"] >= m["away_form_pct"] + 15:
        parts.append(f"{home} son 5 maçta %{m['home_form_pct']} form grafiğiyle {away} karşısında momentum üstünlüğüne sahip.")
    elif m["away_form_pct"] >= m["home_form_pct"] + 15:
        parts.append(f"{away} son haftalarda %{m['away_form_pct']} form puanıyla ev sahibine göre daha diri geliyor.")
    else:
        parts.append(f"İki takımın son 5 maç formu birbirine yakın (%{m['home_form_pct']} - %{m['away_form_pct']}).")

    total_xg = round(m["xg_home"] + m["xg_away"], 2)
    parts.append(f"Ev/deplasman gol ortalamaları ve Poisson modeli maçta {m['xg_home']} - {m['xg_away']} (toplam {total_xg} xG) bandına işaret ediyor.")

    if p["pick_key"] in ("over15", "over25", "btts_yes"):
        parts.append(f"1.5 Üst %{m['prob_over15']}, 2.5 Üst %{m['prob_over25']} ve KG Var %{m['prob_btts']} seviyelerinde; gollü senaryo ağır basıyor.")
    elif p["pick_key"] == "under25":
        parts.append(f"Savunma dengesi yüksek; model 2.5 Alt ihtimalini %{100 - m['prob_over25']} olarak hesaplıyor.")
    else:
        parts.append(f"1-X-2 dağılımında %{m['prob_ms1']} / %{m['prob_msx']} / %{m['prob_ms2']} dengesiyle '{p['pick']}' (%{p['confidence']} güven) öne çıkıyor.")

    if m["h2h_avg_goals"] is not None and m["h2h_count"] >= 3:
        parts.append(f"Son {m['h2h_count']} karşılaşmada maç başı {m['h2h_avg_goals']} gol ortalaması yakalandı.")

    if p["injuries"]:
        parts.append(f"Eksikler: {', '.join(p['injuries'][:2])}.")

    return " ".join(parts)


def maybe_polish_with_gemini(picks, gemini_key):
    """Opsiyonel GEMINI_API_KEY varsa secilen maclarin yorumunu tek istekte akici Turkce spor yorumuna cevirir."""
    if not gemini_key or not picks:
        return

    compact = []
    for i, p in enumerate(picks):
        compact.append({
            "index": i,
            "match": f"{p['home']} - {p['away']}",
            "league": p["league"],
            "pick": p["pick"],
            "confidence": p["confidence"],
            "metrics": p["metrics"],
            "injuries": p["injuries"],
        })

    prompt = (
        f"Aşağıdaki {len(picks)} futbol maçının istatistiklerine bakarak her maç için EN FAZLA 2-3 kısa cümlelik, "
        "abartısız, tamamen verilere dayalı Türkçe taktik analiz yaz. Kesin kazanır veya banko gibi ifadeler kullanma. "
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

    # Yedek schedule (10:47) calistiginda 10:17 zaten basardiysa bosuna API harcama
    if event_name == "schedule" and already_refreshed_this_morning(out_path, today_iso):
        print(f"[ATLANDI] {today_iso} gunu icin sabah bulteni zaten guncel. API kotasi korundu.")
        return

    print(f"[BASLADI] {today_iso} ({now_tr.strftime('%H:%M')} TR) coklu lig taramasi (Min Guven: %{MIN_CONFIDENCE})...")

    # 1. Gunun tum fiksturu (1 API istegi)
    fixtures = api_get("/fixtures", {"date": today_iso, "timezone": "Europe/Istanbul"}, api_key)
    if not fixtures:
        print("[UYARI] API-Football'dan fikstur donmedi (kota veya baglanti sorunu). Mevcut dosya korunuyor.", file=sys.stderr)
        return

    upcoming = [f for f in fixtures if ((f.get("fixture") or {}).get("status") or {}).get("short") == "NS"]

    # 2. Tum oncelikli liglerden dengeli (round-robin) aday secimi
    candidates = select_diverse_candidates(upcoming, MAX_CANDIDATES, MAX_PER_LEAGUE_SCAN)
    scanned_leagues = sorted(set((f.get("league") or {}).get("name", "?") for f in candidates))
    print(f"[BILGI] {len(upcoming)} baslamamis mac bulundu. {len(scanned_leagues)} farkli ligden {len(candidates)} aday taraniyor: {', '.join(scanned_leagues)}")

    analyzed = []
    for fx in candidates:
        fid = (fx.get("fixture") or {}).get("id")
        if not fid:
            continue
        pred_list = api_get("/predictions", {"fixture": fid}, api_key)
        if not pred_list:
            continue
        result = analyze_fixture(fx, pred_list[0])
        if result is not None:
            analyzed.append(result)
        time.sleep(0.25)

    analyzed.sort(key=lambda x: (x["score_rank"], x["confidence"]), reverse=True)

    # Lig cesitliligi: ayni ligden en fazla MAX_PER_LEAGUE_PICK
    top_picks = []
    league_counts = defaultdict(int)
    leftover = []
    for item in analyzed:
        lid = item.get("league_id")
        if league_counts[lid] < MAX_PER_LEAGUE_PICK:
            top_picks.append(item)
            league_counts[lid] += 1
        else:
            leftover.append(item)
        if len(top_picks) >= TOP_PICKS_COUNT:
            break

    if len(top_picks) < TOP_PICKS_COUNT:
        for item in leftover:
            if len(top_picks) >= TOP_PICKS_COUNT:
                break
            top_picks.append(item)

    # Secilen maclar icin sakatlik + dogrulanmis piyasa orani cek
    for pick in top_picks:
        fid = pick["fixture_id"]
        inj = api_get("/injuries", {"fixture": fid}, api_key)
        enrich_injuries(pick, inj)
        odds = api_get("/odds", {"fixture": fid}, api_key)
        enrich_market_odds(pick, odds)
        pick["analysis"] = build_rule_based_turkish_analysis(pick)
        time.sleep(0.25)

    maybe_polish_with_gemini(top_picks, gemini_key)

    output = {
        "date": today_iso,
        "updated_at": now_tr.strftime("%d.%m.%Y %H:%M"),
        "engine": f"API-Football v3 (%{MIN_CONFIDENCE}+ Filtre • {len(scanned_leagues)} Lig)" + (" + Gemini AI" if gemini_key else ""),
        "scanned_matches": len(candidates),
        "min_confidence": MIN_CONFIDENCE,
        "picks": top_picks,
    }

    os.makedirs("data", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(output, f, ensure_ascii=False, indent=2)

    print(f"[TAMAMLANDI] %{MIN_CONFIDENCE}+ guven barajini gecen {len(top_picks)} mac {out_path} dosyasina yazildi.")


if __name__ == "__main__":
    run_pipeline()
