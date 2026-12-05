#!/usr/bin/env python3
"""
KUPON-2049 // Gunluk 3 Mac Analiz Botu
API-Football v3 + Poisson Gol Modeli + Form/Ev-Deplasman/H2H + Sakatliklar
Opsiyonel: GEMINI_API_KEY tanimliysa taktik yorumlari Gemini ile Turkce zenginlestirir.
Gunluk API butcesi: ~15 istek (Ucretsiz 100 istek/gun limitinin cok altinda).
"""

import os
import sys
import json
import math
import time
from datetime import datetime, timezone, timedelta
import requests

API_BASE = "https://v3.football.api-sports.io"
TR_TZ = timezone(timedelta(hours=3))

# Oncelikli ligler (API-Football League ID -> Oncelik Puani)
PRIORITY_LEAGUES = {
    203: 100,  # Turkiye Super Lig
    2: 98,     # UEFA Champions League
    3: 95,     # UEFA Europa League
    848: 92,   # UEFA Conference League
    39: 96,    # Premier League
    140: 94,   # La Liga
    135: 93,   # Serie A
    78: 92,    # Bundesliga
    61: 88,    # Ligue 1
    88: 84,    # Eredivisie
    94: 83,    # Liga Portugal
    204: 82,   # Turkiye 1. Lig
    40: 80,    # Championship
    144: 78,   # Belgian Pro League
    179: 76,   # Scottish Premiership
    197: 75,   # Super League Greece
    218: 74,   # Austrian Bundesliga
    207: 73,   # Swiss Super League
    71: 72,    # Brasileirao Serie A
    128: 71,   # Argentina Liga Profesional
    253: 70,   # MLS
    45: 76,    # FA Cup
    143: 75,   # Copa del Rey
    137: 75,   # Coppa Italia
    81: 75,    # DFB Pokal
    206: 78,   # Turkiye Kupasi
}

MAX_CANDIDATES = 14   # Gunluk 100 istek limitini korumak icin en iyi 8 aday derin taranir
TOP_PICKS_COUNT = 6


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


def poisson_pmf(lam, k):
    if lam <= 0:
        return 1.0 if k == 0 else 0.0
    return (math.exp(-lam) * (lam ** k)) / math.factorial(k)


def compute_poisson_markets(lam_home, lam_away, max_goals=6):
    """0..6 gol matrisiyle MS, Cifte Sans, 2.5 Ust/Alt, 1.5 Ust ve KG Var olasiliklari."""
    lam_h = max(0.25, min(3.8, lam_home))
    lam_a = max(0.20, min(3.6, lam_away))

    p_home = 0.0
    p_draw = 0.0
    p_away = 0.0
    p_over25 = 0.0
    p_over15 = 0.0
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
            if hg + ag >= 3:
                p_over25 += p
            if hg + ag >= 2:
                p_over15 += p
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
        "over25": p_over25,
        "under25": max(0.0, 1.0 - p_over25),
        "over15": p_over15,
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
    """Tek bir mac icin kritik bilesenleri (ev/deplasman, son 5 form, H2H, Poisson xG) skorlar."""
    fx = fixture.get("fixture", {})
    lg = fixture.get("league", {})
    tm = fixture.get("teams", {})

    home_name = tm.get("home", {}).get("name", "Ev Sahibi")
    away_name = tm.get("away", {}).get("name", "Deplasman")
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
    comp = pred_payload.get("comparison", {})
    preds = pred_payload.get("predictions", {})
    h2h_list = pred_payload.get("h2h", []) or []

    # 1. Ev / Deplasman gol ortalamalari
    h_league = h_data.get("league", {}) or {}
    a_league = a_data.get("league", {}) or {}

    h_gf_home = safe_float(((h_league.get("goals") or {}).get("for") or {}).get("average", {}).get("home"), 1.35)
    h_ga_home = safe_float(((h_league.get("goals") or {}).get("against") or {}).get("average", {}).get("home"), 1.10)
    a_gf_away = safe_float(((a_league.get("goals") or {}).get("for") or {}).get("average", {}).get("away"), 1.15)
    a_ga_away = safe_float(((a_league.get("goals") or {}).get("against") or {}).get("average", {}).get("away"), 1.35)

    # 2. Son 5 mac momentumu (gol ortalamasi + form %)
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

    # 3. Agirlikli Beklenen Gol (xG) hesabi:
    # %55 Ev/Deplasman ortalamasi + %45 Son 5 mac momentumu, + ufak ev sahibi avantaji
    xg_home = (0.55 * ((h_gf_home + a_ga_away) / 2.0) + 0.45 * ((h_l5_gf + a_l5_ga) / 2.0)) * 1.04
    xg_away = (0.55 * ((a_gf_away + h_ga_home) / 2.0) + 0.45 * ((a_l5_gf + h_l5_ga) / 2.0)) * 0.97

    # Form farki kucuk bir carpanla yansitilir (+/- %8)
    form_edge = max(-0.08, min(0.08, (h_form_pct - a_form_pct) / 600.0))
    xg_home = max(0.30, xg_home * (1.0 + form_edge))
    xg_away = max(0.25, xg_away * (1.0 - form_edge))

    # 4. Poisson market olasiliklari
    poiss = compute_poisson_markets(xg_home, xg_away)

    # API-Football kendi 1X2 yuzdeleriyle %70 Poisson + %30 API harmani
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

    # 6. Aday tahmin seceneklerini puanla (guven + oynanabilirlik dengesi)
    # Cok dusuk oranli (or. %88 cikan 1X) secimler yerine makul degerli tercihleri one cikarir
    candidates = [
        ("MS 1", "ms1", poiss["ms1"], 1.06 if (h_form_pct - a_form_pct) >= 15 else 1.00),
        ("MS 2", "ms2", poiss["ms2"], 1.06 if (a_form_pct - h_form_pct) >= 15 else 1.00),
        ("2.5 Üst", "over25", poiss["over25"], 1.05 if (h2h_count >= 3 and h2h_over25 >= 3) else 1.00),
        ("2.5 Alt", "under25", poiss["under25"], 1.04 if (h2h_count >= 3 and h2h_over25 <= 1) else 1.00),
        ("KG Var", "btts_yes", poiss["btts_yes"], 1.05 if (h2h_count >= 3 and h2h_btts >= 3) else 1.00),
        ("1X Çifte Şans", "dc1x", poiss["dc1x"], 0.76),  # Yalnizca ana marketler dengedeyken
        ("X2 Çifte Şans", "dcx2", poiss["dcx2"], 0.76),
    ]

    best_pick = None
    best_score = -1.0
    for label, key, prob, boost in candidates:
        # %52 altindaki secimler ana oneri olmasin; Cifte Sans %75+ olmadikca secilmesin
        if key in ("dc1x", "dcx2") and prob < 0.74:
            continue
        if prob < 0.50:
            continue
        score = prob * boost
        if score > best_score:
            best_score = score
            best_pick = (label, key, prob)

    if not best_pick:
        # En yuksek olasilikli ana secim
        fallback = max(candidates[:5], key=lambda x: x[2])
        best_pick = (fallback[0], fallback[1], fallback[2])
        best_score = fallback[2]

    pick_label, pick_key, pick_prob = best_pick
    confidence = int(round(max(45, min(88, pick_prob * 100))))

    if confidence >= 68:
        risk = "Düşük Risk"
    elif confidence >= 57:
        risk = "Orta Risk"
    else:
        risk = "Değerli / Riskli"

    # Varsayilan adil referans oran (%5 marj dusulmus)
    fair_odds = round(max(1.15, (1.0 / max(0.15, pick_prob)) * 0.94), 2)

    home_form_arr = translate_form(h_league.get("form"))
    away_form_arr = translate_form(a_league.get("form"))

    return {
        "fixture_id": fx.get("id"),
        "league": f"{league_name}" + (f" ({country})" if country and country != "World" else ""),
        "league_priority": PRIORITY_LEAGUES.get(lg.get("id"), 40),
        "kickoff": kickoff_time,
        "home": home_name,
        "away": away_name,
        "pick": pick_label,
        "pick_key": pick_key,
        "confidence": confidence,
        "risk": risk,
        "odds": fair_odds,
        "odds_source": "model",
        "score_rank": round(best_score * 100 + PRIORITY_LEAGUES.get(lg.get("id"), 40) * 0.08, 2),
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


def enrich_market_odds(pick_obj, odds_resp):
    """API-Football /odds yanitindan secilen marketin gercek piyasa oranini cekmeye calisir."""
    if not odds_resp:
        return
    bookmakers = odds_resp[0].get("bookmakers", []) if isinstance(odds_resp, list) and odds_resp else []
    if not bookmakers:
        return

    key_map = {
        "ms1": (1, "Home"),
        "ms2": (1, "Away"),
        "over25": (5, "Over 2.5"),
        "under25": (5, "Under 2.5"),
        "btts_yes": (8, "Yes"),
        "dc1x": (12, "Home/Draw"),
        "dcx2": (12, "Draw/Away"),
    }
    target = key_map.get(pick_obj["pick_key"])
    if not target:
        return
    target_bet_id, target_val = target

    found_odds = []
    for bm in bookmakers[:4]:
        for bet in bm.get("bets", []):
            if bet.get("id") == target_bet_id:
                for v in bet.get("values", []):
                    if str(v.get("value", "")).strip().lower() == target_val.lower():
                        o = safe_float(v.get("odd"), 0.0)
                        if o >= 1.05:
                            found_odds.append(o)
    if found_odds:
        pick_obj["odds"] = round(sum(found_odds) / len(found_odds), 2)
        pick_obj["odds_source"] = "piyasa"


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

    if p["pick_key"] in ("over25", "btts_yes"):
        parts.append(f"2.5 Üst olasılığı %{m['prob_over25']}, KG Var olasılığı %{m['prob_btts']} seviyesinde; hücum aksiyonlarının öne çıkması bekleniyor.")
    elif p["pick_key"] == "under25":
        parts.append(f"Savunma dengesi yüksek; model 2.5 Alt ihtimalini %{100 - m['prob_over25']} olarak hesaplıyor.")
    else:
        parts.append(f"1-X-2 dağılımında %{m['prob_ms1']} / %{m['prob_msx']} / %{m['prob_ms2']} dengesiyle '{p['pick']}' en tutarlı seçenek görünüyor.")

    if m["h2h_avg_goals"] is not None and m["h2h_count"] >= 3:
        parts.append(f"Son {m['h2h_count']} karşılaşmada maç başı {m['h2h_avg_goals']} gol ortalaması yakalandı.")

    if p["injuries"]:
        parts.append(f"Eksikler: {', '.join(p['injuries'][:2])}.")

    return " ".join(parts)


def maybe_polish_with_gemini(picks, gemini_key):
    """Opsiyonel GEMINI_API_KEY varsa 3 macin yorumunu tek istekte akici Turkce spor yorumuna cevirir."""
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
        "Aşağıdaki 6 futbol maçının istatistiklerine bakarak her maç için EN FAZLA 2-3 kısa cümlelik, "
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

    if not api_key:
        print("[HATA] API_FOOTBALL_KEY ortami tanimli degil! GitHub Secrets kismina ekleyin.", file=sys.stderr)
        sys.exit(1)

    now_tr = datetime.now(TR_TZ)
    today_iso = now_tr.strftime("%Y-%m-%d")
    print(f"[BASLADI] {today_iso} gunu icin maclar taraniyor...")

    # 1. Gunun tum fiksturu (1 API istegi)
    fixtures = api_get("/fixtures", {"date": today_iso, "timezone": "Europe/Istanbul"}, api_key)
    upcoming = [f for f in fixtures if ((f.get("fixture") or {}).get("status") or {}).get("short") == "NS"]

    # Oncelikli liglere gore sirala
    upcoming.sort(
        key=lambda f: (
            PRIORITY_LEAGUES.get((f.get("league") or {}).get("id"), 0),
            -((f.get("fixture") or {}).get("timestamp") or 0),
        ),
        reverse=True,
    )

    candidates = upcoming[:MAX_CANDIDATES]
    print(f"[BILGI] Toplam {len(upcoming)} baslamamis mac bulundu. En iyi {len(candidates)} aday analiz ediliyor...")

    analyzed = []
    for fx in candidates:
        fid = (fx.get("fixture") or {}).get("id")
        if not fid:
            continue
        pred_list = api_get("/predictions", {"fixture": fid}, api_key)
        if not pred_list:
            continue
        result = analyze_fixture(fx, pred_list[0])
        analyzed.append(result)
        time.sleep(0.35)  # Rate-limit nezaketi

    # En yuksek skorlu 3 maci sec
    analyzed.sort(key=lambda x: x["score_rank"], reverse=True)
    top3 = analyzed[:TOP_PICKS_COUNT]

    # Sadece secilen 3 mac icin sakatlik + piyasa orani cek (toplam +6 istek)
    for pick in top3:
        fid = pick["fixture_id"]
        inj = api_get("/injuries", {"fixture": fid}, api_key)
        enrich_injuries(pick, inj)
        odds = api_get("/odds", {"fixture": fid}, api_key)
        enrich_market_odds(pick, odds)
        pick["analysis"] = build_rule_based_turkish_analysis(pick)
        time.sleep(0.35)

    maybe_polish_with_gemini(top3, gemini_key)

    output = {
        "date": today_iso,
        "updated_at": now_tr.strftime("%d.%m.%Y %H:%M"),
        "engine": "API-Football v3 + Poisson/Form Modeli" + (" + Gemini AI" if gemini_key else ""),
        "scanned_matches": len(upcoming),
        "picks": top3,
    }

    os.makedirs("data", exist_ok=True)
    out_path = os.path.join("data", "gunun-maclari.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(output, f, ensure_ascii=False, indent=2)

    print(f"[TAMAMLANDI] {len(top3)} mac {out_path} dosyasina yazildi.")


if __name__ == "__main__":
    run_pipeline()
