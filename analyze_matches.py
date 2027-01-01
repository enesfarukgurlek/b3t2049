#!/usr/bin/env python3
"""
KUPON-2049 // Gunluk 2x3 Saglam Kupon Analiz Botu (v11.6 - 3./4. Alt Lig Kupon Yasagi + Ust Lig MS1/2.5U Kalibrasyonu + 38 Genis Bahis Marketi (IY/Yari Kazanir/2-3 Gol/Takim Gol/Kombine) + Otomatik Supabase Karneleme + Bulten Koruma + Genisletilmis Lig Radari (Hollanda/Portekiz/2.Ligler + Avrupa Saglam Adaylari) + Siki Takim Eslesme Kilidi (Sifir Capraz-Mac Oran Karismasi) + Kapali/Kismi 1-X-2 Korumasi)
Ozellikler:
1) Turkiye & Avrupa Onceligi + Saat Siniri (09:00 - 23:15 TR):
   - Normal gunlerde yalnizca Turkiye ve Avrupa liglerindeki 23:15 TR oncesi maclar taranir.
   - Amerika / Asya-Pasifik ligleri ve gece gec saatli maclar YALNIZCA o gun Avrupa/Turkiye
     bulteni neredeyse tamamen bossa (< 8 uygun mac) acil yedek olarak devreye girer.
2) 3.5 Alt Patlama & Lig Korumasi:
   - Hollanda, Almanya 1/2, Avusturya, Isvicre, Norvec, MLS gibi yuksek tempolu liglerde 3.5 Alt yasaklanir.
   - Son 5 macta yuksek toplam gol (>3.15/mac), H2H'de 4+ gollu mac gecmisi veya farkli maglubiyet/galibiyet
     patlama riski olan takimlar elenir.
3) Bedava Gelen Clean Sheet & Failed-to-Score + Ev/Deplasman Hakimiyeti (0 Ekstra Kredi):
   - Gol yememe (clean_sheet) ve gol atamama (failed_to_score) oranlari 1.5 Ust ve 2.5/3.5 Alt kararlarina islenir.
   - Evinde kaybetmeme / deplasmanda yenilme oranlari 1X, X2 ve MS 1/2 secimlerinde zorunlu esik olarak kullanilir.
4) Secim ONCESI Aktif Sakatlik / Eksik Kadro Filtresi:
   - Finalist ~10 macin sakat/cezali listesi son 6 mac secilmeden ONCE cekilir; ciddi kadro krizi (5+ eksik)
     olan takimlar Saglam 1'den cikarilir veya elenir.
5) Fikstur Yogunlugu & Avrupa/Kupa Rotasyon Korumasi (2 API Kredisi):
   - Yakin +/- 3 gunde UEFA (CL/EL/ECL) veya ulusal kupa maci olan takimlar tespit edilir;
     yorgunluk/rotasyon riskli favoriler Saglam 1'de dogrudan MS 1/2 olarak secilmez.
6) Canli Yasal Iddaa / Nesine Oran Motoru (0 Kredi) + Piyasa Onayi + 10 istek/dk Hiz Korumasi + Karne.
"""

import os
import re
import sys
import json
import math
import random
import time
import hashlib
import statistics
import unicodedata
from difflib import SequenceMatcher
from itertools import combinations
from collections import defaultdict, deque
from datetime import datetime, timezone, timedelta
import xml.etree.ElementTree as ET
from urllib.parse import quote_plus
import requests

API_BASE = "https://v3.football.api-sports.io"
TR_TZ = timezone(timedelta(hours=3))

# Supabase varsayilan baglanti (GitHub Secrets tanimli degilse bile kullanici tahminlerini otomatik sonuclandirir)
DEFAULT_SUPABASE_URL = "https://xfwkmuhdphuwsbfctbcu.supabase.co"
DEFAULT_SUPABASE_KEY = "sb_publishable_eS8xpka472GpyWJptMka_Q_EOMQIKYj"

# =============================================================================
# KUPON BOYUTLARI & KARNE BASLANGICI
# =============================================================================
SAFE1_COUPON_SIZE = 4
SAFE2_COUPON_SIZE = 4
BTTS_COUPON_SIZE = 4
SCORECARD_START_DATE = "2026-12-06"

# Saat siniri: 11:00 - 23:45 TR (Erken ogle maclari ve 23:30 Portekiz maclari dahil, gece yarisi / Amerika maclarini eler)
MIN_KICKOFF_HOUR_TR = 11
MAX_KICKOFF_HOUR_TR = 23
MAX_KICKOFF_MIN_TR = 45

# 1. ONCELIK: Turkiye & Avrupa 1. Ligleri + UEFA Kupalari
TR_EU_TIER1_LEAGUES = {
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
}

# 2. YEDEK: Turkiye 1. Lig, Avrupa 2. Ligleri, Balkan 1. Ligleri & Avrupa Yerel Kupalari
TR_EU_TIER2_LEAGUES = {
    # Avrupa 2. Ligleri & Alt Profesyonel Ligler
    204: 84,   # Turkiye 1. Lig
    307: 83,   # Saudi Pro League
    40: 82,    # England Championship
    41: 80,    # England League One
    42: 78,    # England League Two
    89: 80,    # Netherlands Eerste Divisie (Hollanda 1. Lig)
    79: 79,    # Germany 2. Bundesliga
    136: 79,   # Italy Serie B
    141: 79,   # Spain La Liga 2
    62: 78,    # France Ligue 2
    95: 77,    # Liga Portugal 2
    145: 76,   # Belgium Challenger Pro League
    180: 75,   # Scotland Championship
    219: 75,   # Austria 2. Liga
    208: 75,   # Switzerland Challenge League
    120: 74,   # Denmark 1. Division
    107: 74,   # Poland I Liga
    346: 73,   # Czech FNL
    # Balkan & Orta Avrupa 1. Ligleri
    283: 75,   # Romania Liga I
    286: 75,   # Serbia Super Liga
    271: 75,   # Hungary NB I
    172: 74,   # Bulgaria First League
    # Avrupa Yerel Kupalari
    45: 79,    # FA Cup (England)
    48: 78,    # EFL Cup (England)
    143: 79,   # Copa del Rey (Spain)
    137: 79,   # Coppa Italia (Italy)
    81: 79,    # DFB Pokal (Germany)
    66: 78,    # Coupe de France (France)
    206: 79,   # Turkiye Kupasi (Turkey)
    90: 78,    # KNVB Beker (Netherlands)
    96: 78,    # Taca de Portugal (Portugal)
    97: 77,    # Taca da Liga (Portugal)
    147: 77,   # Belgian Cup (Belgium)
    181: 77,   # Scottish FA Cup (Scotland)
    185: 76,   # Scottish League Cup (Scotland)
    220: 77,   # OFB Cup (Austria)
    209: 77,   # Schweizer Pokal (Switzerland)
    121: 76,   # DBU Pokalen (Denmark)
    199: 76,   # Greek Cup (Greece)
    108: 76,   # Polish Cup (Poland)
    347: 75,   # Czech Cup (Czech Republic)
    285: 75,   # Cupa Romaniei (Romania)
}

# Dinamik Avrupa Yerel Kupa Tespiti (listede acik ID'si olmayan resmi erkek ulusal kupalari da yakalar)
EUROPEAN_DOMESTIC_CUP_COUNTRIES = {
    "Turkey", "England", "Spain", "Italy", "Germany", "France", "Netherlands",
    "Portugal", "Belgium", "Scotland", "Austria", "Switzerland", "Denmark",
    "Norway", "Sweden", "Poland", "Czech-Republic", "Greece", "Croatia",
    "Romania", "Serbia", "Hungary", "Bulgaria", "Slovakia", "Slovenia", "Ukraine",
}
_CUP_INCLUDE_KW = ("cup", "kupa", "pokal", "copa", "coppa", "coupe", "beker", "taca", "taça", "pokalen", "pohar", "puchar", "kypello")
_CUP_EXCLUDE_KW = ("women", "femin", "frauen", "dames", "kadin", "kadın", "u17", "u18", "u19", "u20", "u21", "u23", "youth", "junior", "amateur", "regional", "reserve")


def is_european_domestic_cup(fx):
    lg = fx.get("league") or {}
    country = str(lg.get("country") or "").strip()
    if country not in EUROPEAN_DOMESTIC_CUP_COUNTRIES:
        return False
    lname = str(lg.get("name") or "").strip().lower()
    if not lname:
        return False
    if any(bad in lname for bad in _CUP_EXCLUDE_KW):
        return False
    return any(kw in lname for kw in _CUP_INCLUDE_KW)

# 3a. DAR GUN / TATIL YEDEK LIGLERI (YALNIZCA o gun TR+Avrupa 1.+2. liglerde < 22 uygun mac varsa devreye girer!)
# Normal hafta sonlarinda hic taranmaz; dar gunlerde (or. Pazartesi / Noel haftasi) Radar'i en az 15+ maca tamamlar.
LOW_DAY_BACKUP_LEAGUES = {
    43: 76,    # England National League
    233: 75,   # Egypt Premier League
    383: 75,   # Israel Ligat Ha'al
    200: 74,   # Morocco Botola Pro
    305: 74,   # Qatar Stars League
    301: 73,   # UAE Pro League
    408: 73,   # Northern Ireland Premiership
    110: 72,   # Wales Cymru Premier
    50: 71,    # England National League North
    51: 71,    # England National League South
    308: 70,   # Saudi First Division
}

_BACKUP_EXCLUDE_LEAGUE_KW = (
    "women", "femin", "frauen", "dames", "kadin", "kadın",
    "u17", "u18", "u19", "u20", "u21", "u23", "youth", "junior",
    "reserve", "friendly", "friendlies", "amateur", "esports", "virtual", "simulated",
)


def is_playable_men_pro_fixture(fx):
    lg = fx.get("league") or {}
    lname = str(lg.get("name") or "").strip().lower()
    if not lname:
        return False
    if any(bad in lname for bad in _BACKUP_EXCLUDE_LEAGUE_KW):
        return False
    tm = fx.get("teams") or {}
    hn = str((tm.get("home") or {}).get("name") or "")
    an = str((tm.get("away") or {}).get("name") or "")
    if is_reserve_match(hn, an):
        return False
    if " w" in hn.lower()[-2:] or " w" in an.lower()[-2:] or "women" in hn.lower() or "women" in an.lower():
        return False
    return True


# 3b. ACIL YEDEK: Amerika & Asya-Pasifik (YALNIZCA o gun TR+Avrupa bulteni darsa!)
AMERICAS_APAC_EMERGENCY_LEAGUES = {
    71: 70,    # Brasileirao Serie A
    128: 70,   # Argentina Liga Profesional
    253: 68,   # USA MLS
    262: 68,   # Mexico Liga MX
    188: 68,   # Australia A-League
    98: 67,    # Japan J1 League
    292: 66,   # South Korea K-League 1
    13: 72,    # Copa Libertadores
}

# 3.5 Alt / 2.5 Alt icin YASAKLI yuksek tempolu / patlamali ligler
HIGH_TEMPO_NO_UNDER_LEAGUES = {
    88,   # Eredivisie
    89,   # Netherlands Eerste Divisie
    78,   # Bundesliga
    79,   # 2. Bundesliga
    218,  # Austrian Bundesliga
    219,  # Austria 2. Liga
    207,  # Swiss Super League
    208,  # Switzerland Challenge League
    103,  # Norwegian Eliteserien
    253,  # MLS
    188,  # Australia A-League
    307,  # Saudi Pro League (yuksek tempo / Alt kapali)
}

# 3.5 Alt icin KONTROLLU / DUSUK SKORLU ligler (bonus)
CONTROLLED_UNDER_LEAGUES = {
    135,  # Serie A
    140,  # La Liga
    61,   # Ligue 1
    197,  # Super League Greece
    94,   # Liga Portugal
    136,  # Serie B
    141,  # La Liga 2
    62,   # Ligue 2
    283,  # Romania Liga I
    128,  # Argentina Liga Profesional
}

# v11.5 DAR 2.5 ALT FILTRESI: Yalnizca kontrollu 1. ligler (2. ligler ve egzotik alt ligler KAPALI!)
UNDER25_CONTROLLED_TIER1_LEAGUES = {
    135,  # Serie A
    140,  # La Liga
    61,   # Ligue 1
    197,  # Super League Greece
    94,   # Liga Portugal
    283,  # Romania Liga I
    128,  # Argentina Liga Profesional
}

# v11.6: 3. ve 4. alt ligler (yuksek varyansli Ingiltere League One/Two, National League vb.) resmi kuponlara KAPALI (yalnizca Radar!)
NO_COUPON_LOWER_LEAGUES = {41, 42, 43, 50, 51, 308}

# v11.6: Ust lig + elit 2. lig havuzu (net ev sahibi hakimiyetinde MS 1 esigi esnetilir)
UPPER_MS1_LEAGUES = set(TR_EU_TIER1_LEAGUES.keys()) | {40, 79, 136, 141, 62, 204, 307}

# Resmi kuponlara (Saglam 1/2) girebilecek dogrulanmis lig havuzu (3./4. alt ligler & bilinmeyen egzotik alt ligler haric)
KNOWN_COUPON_LEAGUES = (
    (
        set(TR_EU_TIER1_LEAGUES.keys())
        | set(TR_EU_TIER2_LEAGUES.keys())
        | set(LOW_DAY_BACKUP_LEAGUES.keys())
        | set(AMERICAS_APAC_EMERGENCY_LEAGUES.keys())
    )
    - NO_COUPON_LOWER_LEAGUES
)

# KG Var (Karsilikli Gol) icin acik ve hucum odakli ligler (bonus)
HIGH_BTTS_LEAGUES = {
    88,   # Eredivisie
    89,   # Netherlands Eerste Divisie
    78,   # Bundesliga
    79,   # 2. Bundesliga
    218,  # Austrian Bundesliga
    207,  # Swiss Super League
    103,  # Norwegian Eliteserien
    39,   # Premier League
    203,  # Turkiye Super Lig
    144,  # Belgian Pro League
    119,  # Danish Superliga
    253,  # MLS
    188,  # Australia A-League
    307,  # Saudi Pro League (yuksek tempo / Alt kapali)
}

# UEFA Avrupa Kupalari Ayrimi:
# - Sampiyonlar Ligi (2) & Avrupa Ligi (3): Lig basi mac limiti YOK (kriteri gecen 6/6 mac gelebilir)
# - Konferans Ligi (848): Toplam en fazla 3 mac siniri + deplasman taraf bahisleri KAPALI
# - Tum UEFA kupalarinda ({2, 3, 848}) canli piyasa agirligi %68'e cikarilir (kucuk orneklem korumasi)
UEFA_UNLIMITED_LEAGUES = {2, 3}
UEFA_CONFERENCE_LEAGUE_ID = 848
UEFA_COMPETITIONS = {2, 3, 848}
MAX_UECL_GLOBAL_PICK = 3

# Buyuk Avrupa Yerel Kupalari (%68 piyasa agirligi, 2. lig cezasi 0, Radar oncelikli; kupa deplasman yasagi korunur)
MAJOR_DOMESTIC_CUPS = {
    45,   # FA Cup (England)
    48,   # EFL Cup (England)
    143,  # Copa del Rey (Spain)
    137,  # Coppa Italia (Italy)
    81,   # DFB Pokal (Germany)
    66,   # Coupe de France (France)
    206,  # Turkiye Kupasi (Turkey)
    90,   # KNVB Beker (Netherlands)
    96,   # Taca de Portugal (Portugal)
    97,   # Taca da Liga (Portugal)
}

# RADAR EKRANI LIGLERI (v8.24):
# UEFA (CL/EL/ECL) + 5 Buyuk Lig + Turkiye Super Lig & 1. Lig + Hollanda + Portekiz + 4 Buyuk 2. Lig + Buyuk Kupalar
RADAR_FEATURED_LEAGUES = {
    2: 100,    # UEFA Champions League
    3: 99,     # UEFA Europa League
    848: 98,   # UEFA Conference League
    203: 97,   # Turkiye Super Lig
    39: 96,    # Premier League
    140: 95,   # La Liga
    135: 94,   # Serie A
    78: 93,    # Bundesliga
    61: 92,    # Ligue 1
    88: 91,    # Hollanda Eredivisie
    94: 90,    # Portekiz Liga Portugal
    144: 90,   # Belcika Pro League
    179: 89,   # Iskocya Premiership
    204: 89,   # Turkiye 1. Lig
    40: 88,    # England Championship
    79: 87,    # Germany 2. Bundesliga
    136: 87,   # Italy Serie B
    141: 87,   # Spain La Liga 2
    307: 86,   # Saudi Pro League
    45: 86,    # FA Cup
    48: 85,    # EFL Cup
    137: 85,   # Coppa Italia
    143: 85,   # Copa del Rey
    81: 85,    # DFB Pokal
    206: 85,   # Turkiye Kupasi
    66: 84,    # Coupe de France
    96: 84,    # Taca de Portugal
    90: 84,    # KNVB Beker
}

# 2. Lig Radar havuzu (hafta sonu 25+ maclik yigilmada diger Avrupa 1. liglerini ezmemesi icin dengeli kademede taranir)
RADAR_TIER2_FEATURED = {204, 40, 79, 136, 141, 307}
MAX_EU_CANDIDATES_IN_RADAR = 8
MIN_RADAR_TARGET = 15          # v11.5: Dar gunlerde bile Radarda en az 15 mac hedefi (0 ekstra kredi)

# Deplasman taraf bahislerinin (X2, MS 2, Dep 1.5 Ust, MS 2 & 1.5 Ust) YASAKLI oldugu ligler:
# Tum 2. ligler (TFF 1. Lig dahil), Konferans Ligi (848), ulusal kupalar, Balkan ligleri ve acil yedek ligler
# v11.6: Deplasman / MS 2 yasagi tamamen kaldirildi — tum liglerde canli piyasa + istatistik + simulasyon onayiyla serbest!
NO_AWAY_PICK_LEAGUES = set()

# v11.6: Guclu deplasman favorisi (MS 2) kalibrasyonu tum ust ligler + elit 2. liglerde (UPPER_MS1_LEAGUES ile esit)
UPPER_MS2_LEAGUES = set(UPPER_MS1_LEAGUES)

# Fikstur yogunlugu / rotasyon taramasinda izlenecek UEFA & Kupa ligleri
UEFA_AND_CUP_LEAGUES = {2, 3, 848, 45, 48, 143, 137, 81, 66, 206, 90, 96, 97, 147, 181, 185, 220, 209, 121, 199, 108, 347, 285, 13}

PREFERRED_BOOKMAKERS = {8, 4, 6, 11, 1, 2, 3, 16, 32}

# Tarama ve Oran Sinirlari
DEFAULT_MAX_CANDIDATES = 68    # Tam 100 kotada ~68 mac (Genisletilmis Radar + Avrupa 1. Ligleri) + 10 sakatlik + 2 rotasyon = ~82 istek
MAX_PER_LEAGUE_SCAN = 3
DEFAULT_MAX_ODDS_CHECK = 12
MAX_INJURY_PRECHECK = 12       # Resmi kuponlar (2x3-4) secilmeden ONCE sakatlik kontrolu yapilacak finalist sayisi
MAX_PER_LEAGUE_PICK = None     # v11.5: Lig basi kupon siniri kaldirildi (saf kalite oncelikli)

# Yasal Bahis (Iddaa) Marj Kalibrasyonu
IDDAA_GLOBAL_MULTIPLIER = 0.91
IDDAA_MODEL_PAYOUT = 0.86
IDDAA_PAYOUT_FOR_IMPLIED = 0.87

# Saglam Kupon Yasal Oran Bandi (v11.5: >= 1.26 taban, 1.85 deger tavani, tum ligler esit kriterde!)
SAFE_MIN_ODDS = 1.26
SAFE_MAX_ODDS = 1.85
UNDER25_MIN_ODDS = 1.55           # v11.5: 2.5 Alt icin minimum @1.55 deger tabani
UNDER25_MAX_XG = 1.95             # v11.5: 2.5 Alt icin maksimum toplam 1.95 xG siniri
SAFE_SWEET_MIN = 1.32
SAFE_SWEET_MAX = 1.72
COMBO25_MAX_ODDS = 1.95           # MS 1/2 & 2.5 Ust kombine marketi tavan orani
RADAR_MIN_ODDS = 1.20             # v11.5: Radar ekraninda <1.20 olu oran kesin yasagi
SIM_RUNS = 5000                   # v11.5: Mac basi 5.000 iki-yarili oyun-durumu + Dixon-Coles simulasyonu
MAX_EDITOR_INTEL_MATCHES = 12     # v11.5: Gunluk canli web istihbarati + Editor Masasi limiti (Kupon + En Iyi Radar)

# Gercekten macin seyrini degistiren yuksek atmosferli / kale statli takimlar
# (Sadece bu kuluplerde veya ic saha yenilmezligi >=%75 olanlarda seyirci baskisi faktor sayilir!)
FORTRESS_HOME_TEAMS = {
    "galatasaray", "fenerbahce", "besiktas", "trabzonspor", "goztepe", "konyaspor",
    "liverpool", "newcastle", "aston villa", "leeds", "celtic", "rangers",
    "borussia dortmund", "eintracht frankfurt", "union berlin", "stuttgart",
    "marseille", "lens", "lyon", "athletic bilbao", "atletico madrid", "real betis", "sevilla", "osasuna",
    "napoli", "roma", "atalanta", "inter", "feyenoord", "ajax", "psv",
    "benfica", "porto", "sporting cp", "olympiacos", "paok", "panathinaikos", "aek athens",
    "crvena zvezda", "partizan", "hajduk split", "dinamo zagreb", "legia warszawa",
    "boca juniors", "river plate", "flamengo", "palmeiras", "al ittihad",
}

# KG Var (BTTS) Ozel Yasal Oran Bandi (v11.5: Olumcul dusuk form kilidi + 1.32-1.85 bandi)
BTTS_MIN_ODDS = 1.32
BTTS_MAX_ODDS = 1.85
BTTS_SWEET_MIN = 1.38
BTTS_SWEET_MAX = 1.80
BTTS_MIN_MARKET_TRUE_PROB = 0.46

# Piyasa Uyum Kilidi & Deger (Value) Esikleri
MAX_MODEL_OVERCONFIDENCE = 0.13
MAX_MARKET_FAV_OVERHYPE = 0.11    # Taraf bahislerinde (MS 1/2) piyasa simülasyondan >%11 şişikse favori tuzağını ele
UEFA_MARKET_WEIGHT = 0.62         # UEFA/Kupalarda %62 piyasa - %38 simülasyon agirligi
UEFA_MAX_MODEL_OVERCONFIDENCE = 0.11
MIN_MARKET_TRUE_PROB = 0.46       # 1.26-1.85 deger bandini destekler
MIN_CONSENSUS_PROB = 0.58         # Degerli 1.40-1.75 secimlerin onunu acar (1.5 Ust/3.5 Alt ayri >=0.72)
MIN_BTTS_CONSENSUS_PROB = 0.54    # KG Var icin piyasa+model uzlasisi
AWAY_DC_MAX_MS2_ODD = 2.15        # X2 icin deplasman canli 1-X-2 piyasasinda net favori
HOME_DC_MAX_MS1_ODD = 2.75        # 1X icin ev sahibi asiri underdog (>2.75) olmamali
MIN_SAFE1_SCORE = 76.5            # Zorla doldurma yasagi: Saglam 1 kalite tabani (tum liglere acik!)
MIN_SAFE2_SCORE = 72.5            # Zorla doldurma yasagi: Saglam 2 kalite tabani
MIN_BTTS_COUPON_SCORE = 68.5      # 4'lu KG Var Ozel kupon kalite tabani (sadece canli formlu takimlar!)
TIER1_HOME_UNBEATEN_MIN = 0.55    # 1. Liglerde 1X icin ic saha kaybetmeme baraji
TIER2_HOME_UNBEATEN_MIN = 0.68    # 2. Liglerde 1X icin yuksek ic saha kaybetmeme baraji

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


def safe_int(val, default=0):
    if val is None:
        return default
    if isinstance(val, int):
        return val
    try:
        return int(float(str(val).strip()))
    except ValueError:
        return default


def _fmt_below_pct(prob_val, thresh_pct):
    """0.596 < 0.60 gibi sinir degerlerde '%60 (< %60 esigi)' celiskisini onler -> '%59.6' yazar."""
    pct_val = round(float(prob_val) * 100.0, 1)
    if int(round(pct_val)) >= int(thresh_pct):
        return f"%{pct_val:.1f}"
    return f"%{int(round(pct_val))}"



def already_refreshed_this_morning(out_path, today_iso):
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
    # Standart kulup ekleri
    "fc", "fk", "sk", "sc", "ac", "cf", "cd", "ud", "sd", "rc", "rcd", "sv", "tsv", "vfb",
    "vfl", "fsv", "bsc", "bvb", "tsg", "ssv", "spvgg", "sg", "losc", "ogc", "ssc", "acf", "hnk", "gnk", "mke", "as", "ss", "us", "afc", "bk", "if", "ik", "nk", "sl", "gd", "ad",
    "ca", "cp", "ec", "se", "cr", "cs", "club", "clube", "sport", "spor", "futbol", "football",
    "calcio", "de", "del", "la", "le", "les", "los", "las", "der", "den", "van", "von",
    # Turkiye ligleri yaygin sponsor on/son ekleri (canli Iddaa eslesmesini bozmamasi icin)
    "misirlicomtr", "misirli", "com", "tr", "arti", "deger", "atakas", "tumosan",
    "bellona", "rams", "net", "global", "ikas", "sipay", "onvo", "corendon",
    "caykur", "reeder", "solwie", "ahlatci", "siltas", "yapi", "alagoz", "holding",
    "central", "hospital", "geosis", "sms", "grup", "bitexen", "yukatel", "vavacars",
    "mondihome", "emre", "gokdemir", "fitmens", "gomlek", "tredy", "belediyespor",
    "belediye", "buyuksehir", "ugur", "okullari", "kizilkaya", "tarim", "imaj", "altyapi",
}

# Birden cok kulupte ortak bulunan jenerik on/son ekler:
# Tek basina "Real", "United", "City", "Dinamo", "Atletico", "Sporting", "Inter" eslesmesi ASLA iki farkli kulubu eslestiremez!
_SHARED_CLUB_MODIFIERS = {
    "real", "atletico", "atletic", "athletic", "sporting", "deportivo", "racing", "union",
    "united", "city", "town", "county", "rovers", "wanderers", "albion", "wednesday",
    "villa", "forest", "palace", "thistle", "dinamo", "dynamo", "spartak", "lokomotiv",
    "torpedo", "slavia", "sparta", "olympique", "olympiacos", "olympiakos", "olympic",
    "stade", "inter", "internazionale", "nacional", "independiente", "estudiantes",
    "saint", "san", "santa", "sao", "santo", "new", "north", "south", "east", "west",
    "royal", "standard", "borussia", "eintracht", "fortuna", "viktoria", "victoria",
    "rapid", "austria", "red", "star", "young", "boys", "hapoel", "maccabi", "beitar",
    "al", "el", "heart", "midlothian",
}

_CRITICAL_DISAMBIGUATORS = {
    "united", "city", "rovers", "inter", "atletico", "real", "wednesday", "wanderers", "albion", "sporting",
}

_TEAM_ALIASES = {
    "psg": "paris saint germain",
    "paris sg": "paris saint germain",
    "man utd": "manchester united",
    "man united": "manchester united",
    "man city": "manchester city",
    "spurs": "tottenham hotspur",
    "tottenham": "tottenham hotspur",
    "wolves": "wolverhampton wanderers",
    "wolverhampton": "wolverhampton wanderers",
    "qpr": "queens park rangers",
    "nottm forest": "nottingham forest",
    "brighton hove albion": "brighton",
    "brighton and hove albion": "brighton",
    "west bromwich albion": "west brom",
    "west ham united": "west ham",
    "newcastle united": "newcastle",
    "leeds united": "leeds",
    "leicester city": "leicester",
    "norwich city": "norwich",
    "ipswich town": "ipswich",
    "luton town": "luton",
    "hull city": "hull",
    "stoke city": "stoke",
    "swansea city": "swansea",
    "cardiff city": "cardiff",
    "coventry city": "coventry",
    "birmingham city": "birmingham",
    "blackburn rovers": "blackburn",
    "bolton wanderers": "bolton",
    "athletic club": "athletic bilbao",
    "ath bilbao": "athletic bilbao",
    "atl madrid": "atletico madrid",
    "atletico de madrid": "atletico madrid",
    "bayern munchen": "bayern munich",
    "bayern munih": "bayern munich",
    "fc bayern": "bayern munich",
    "koln": "cologne",
    "fc koln": "cologne",
    "nurnberg": "nuremberg",
    "mgladbach": "borussia monchengladbach",
    "monchengladbach": "borussia monchengladbach",
    "gladbach": "borussia monchengladbach",
    "rb leipzig": "leipzig",
    "bayer leverkusen": "leverkusen",
    "st etienne": "saint etienne",
    "st pauli": "saint pauli",
    "kopenhag": "copenhagen",
    "kobenhavn": "copenhagen",
    "fc copenhagen": "copenhagen",
    "kizilyildiz": "crvena zvezda",
    "red star belgrade": "crvena zvezda",
    "red star belgrad": "crvena zvezda",
    "olympiakos": "olympiacos",
    "olympiacos piraeus": "olympiacos",
    "olympiakos piraeus": "olympiacos",
    "inter milan": "inter",
    "inter milano": "inter",
    "internazionale": "inter",
    "ac milan": "milan",
    "as roma": "roma",
    "ss lazio": "lazio",
    "sporting lisbon": "sporting cp",
    "sporting lizbon": "sporting cp",
    "sporting portugal": "sporting cp",
    "glasgow rangers": "rangers",
    "hearts": "heart of midlothian",
    "heart midlothian": "heart of midlothian",
    "alkmaar": "az alkmaar",
    "psv eindhoven": "psv",
    "bodoglimt": "bodo glimt",
    "dynamo kyiv": "dinamo kiev",
    "dynamo kiev": "dinamo kiev",
    "dinamo kyiv": "dinamo kiev",
    "shaktar donetsk": "shakhtar donetsk",
    "istanbul basaksehir": "basaksehir",
    "fatih karagumruk": "karagumruk",
    "caykur rizespor": "rizespor",
    "gaziantep fk": "gaziantep",
    "bodrumspor": "bodrum",
    "bodrum fk": "bodrum",
    "r b leipzig": "leipzig",
    "rasenballsport leipzig": "leipzig",
    "b dortmund": "borussia dortmund",
    "bvb dortmund": "borussia dortmund",
    "dortmund": "borussia dortmund",
    "b monchengladbach": "borussia monchengladbach",
    "m gladbach": "borussia monchengladbach",
    "b m gladbach": "borussia monchengladbach",
    "b munih": "bayern munich",
    "b munich": "bayern munich",
    "b leverkusen": "leverkusen",
    "bayer 04 leverkusen": "leverkusen",
    "e frankfurt": "eintracht frankfurt",
    "w bremen": "werder bremen",
    "u berlin": "union berlin",
    "1 fc union berlin": "union berlin",
    "1 fc koln": "cologne",
    "1 fc nurnberg": "nuremberg",
    "1 fc heidenheim": "heidenheim",
    "heidenheim 1846": "heidenheim",
    "1899 hoffenheim": "hoffenheim",
    "mainz 05": "mainz",
    "schalke 04": "schalke",
    "hannover 96": "hannover",
    "darmstadt 98": "darmstadt",
    "hertha bsc": "hertha",
    "hertha berlin": "hertha",
    "h berlin": "hertha",
    "r madrid": "real madrid",
    "a madrid": "atletico madrid",
    "a bilbao": "athletic bilbao",
    "r sociedad": "real sociedad",
    "r betis": "real betis",
    "m united": "manchester united",
    "m city": "manchester city",
    "c palace": "crystal palace",
    "a villa": "aston villa",
    "n forest": "nottingham forest",
    "o marsilya": "marseille",
    "marsilya": "marseille",
    "olympique de marseille": "marseille",
    "olympique marseille": "marseille",
    "o lyon": "lyon",
    "olympique lyonnais": "lyon",
    "olympique lyon": "lyon",
    "stade rennais": "rennes",
    "stade brestois": "brest",
    "stade brestois 29": "brest",
    "stade de reims": "reims",
    "s lizbon": "sporting cp",
    "s lisbon": "sporting cp",
    "c brugge": "club brugge",
    # Suudi Arabistan Pro Lig (Iddaa / Nesine yazimlari)
    "al hilal saudi": "al hilal",
    "al hilal riyadh": "al hilal",
    "al ittihad jeddah": "al ittihad",
    "al ahli jeddah": "al ahli",
    "al ahli saudi": "al ahli",
    "al shabab riyadh": "al shabab",
    "al ettifaq dammam": "al ettifaq",
    "al taawon": "al taawoun",
    "al qadisiyah": "al qadsiah",
    "al qadisiya": "al qadsiah",
    "al feiha": "al fayha",
    "al khaleej saihat": "al khaleej",
    "al akhdoud": "al okhdood",
    "al wehda mecca": "al wehda",
    # Ingiltere League One (Iddaa / Nesine kisaltmalari)
    "wycombe wanderers": "wycombe",
    "peterborough united": "peterborough",
    "huddersfield town": "huddersfield",
    "charlton athletic": "charlton",
    "wigan athletic": "wigan",
    "stockport county": "stockport",
    "cambridge united": "cambridge",
    "rotherham united": "rotherham",
    "lincoln city": "lincoln",
    "exeter city": "exeter",
    "shrewsbury town": "shrewsbury",
    "crawley town": "crawley",
    "northampton town": "northampton",
    "mansfield town": "mansfield",
    "burton albion": "burton",
    "l orient": "leyton orient",
    # Ingiltere League Two (Iddaa / Nesine kisaltmalari)
    "mk dons": "milton keynes dons",
    "m k dons": "milton keynes dons",
    "milton keynes": "milton keynes dons",
    "afc wimbledon": "wimbledon",
    "crewe alexandra": "crewe",
    "grimsby town": "grimsby",
    "swindon town": "swindon",
    "cheltenham town": "cheltenham",
    "colchester united": "colchester",
    "carlisle united": "carlisle",
    "tranmere rovers": "tranmere",
    "bradford city": "bradford",
    "salford city": "salford",
    "harrogate town": "harrogate",
    "fleetwood town": "fleetwood",
    "accrington stanley": "accrington",
    "doncaster rovers": "doncaster",
    "newport county": "newport",
}

_TOKEN_EXPANSIONS = {
    "utd": "united",
    "st": "saint",
    "ath": "athletic",
    "atl": "atletico",
    "dep": "deportivo",
    "sp": "sporting",
    "munih": "munich",
    "munchen": "munich",
    "beograd": "belgrad",
    "belgrade": "belgrad",
    "kyiv": "kiev",
    "lizbon": "lisbon",
    "kopenhag": "copenhagen",
    "kobenhavn": "copenhagen",
    "olympiakos": "olympiacos",
    "dynamo": "dinamo",
    "atletic": "athletic",
}


def normalize_team_name(name):
    if not name:
        return ""
    s = str(name).translate(_TR_MAP)
    s = unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode("ascii").lower()
    s = re.sub(r"[^a-z0-9\s]", " ", s)
    s = " ".join(s.split())
    if s in _TEAM_ALIASES:
        s = _TEAM_ALIASES[s]
    raw_tokens = [_TOKEN_EXPANSIONS.get(t, t) for t in s.split()]
    tokens = [t for t in raw_tokens if t and t not in _NOISE_WORDS and not (t.isdigit() and t in ("1", "04", "05", "07", "29", "48", "96", "98", "1846", "1848", "1860", "1899", "1909"))]
    if not tokens:
        tokens = raw_tokens
    joined = " ".join(tokens)
    if joined in _TEAM_ALIASES:
        joined = _TEAM_ALIASES[joined]
    return joined

_RESERVE_NAMED_PATTERNS = (
    "castilla",
    "barca atletic",
    "barcelona atletic",
    "sevilla atletico",
    "valencia mestalla",
    "club nxt",
    "rsca futures",
    "sl16",
)


def is_reserve_team(name):
    """
    Jong AZ/Ajax/PSV/Utrecht, II/III, B, U19/U21/U23, Reserves, Castilla,
    Club NXT gibi rezerv/altyapi takimlarini tespit eder.
    Not: Athletic Club, Atletico Madrid, RB Leipzig gibi as takimlara kesinlikle takilmaz.
    """
    if not name:
        return False
    s = str(name).translate(_TR_MAP)
    s = unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode("ascii").lower()
    s = re.sub(r"[^a-z0-9\s]", " ", s)
    s = " ".join(s.split())
    if not s:
        return False
    if re.match(r"^jong\s+", s):
        return True
    if re.search(r"\b(ii|iii|u19|u20|u21|u23|reserves?)\b", s):
        return True
    if re.search(r"\sb$", s):
        return True
    for pat in _RESERVE_NAMED_PATTERNS:
        if pat in s:
            return True
    return False


def is_reserve_match(home_name, away_name):
    return is_reserve_team(home_name) or is_reserve_team(away_name)


def team_similarity(name_a, name_b):
    """
    v8.23 Siki Takim Benzerligi:
    - Rezerv/B takimi as takimla asla eslestirmez (Real Madrid != Real Madrid Castilla).
    - Ortak jenerik ekler (Real, United, City, Atletico, Dinamo, Inter, Sporting) tek basina
      eslesme saglayamaz (Real Avila != Real Murcia, Real Madrid != Real Betis).
    - Ayni sehirdeki rakip kuluplerin celisen ekleri (Real vs Atletico, United vs City) 0.0 doner.
    """
    if not name_a or not name_b:
        return 0.0
    if is_reserve_team(name_a) != is_reserve_team(name_b):
        return 0.0
    na = normalize_team_name(name_a)
    nb = normalize_team_name(name_b)
    if not na or not nb:
        return 0.0
    if na == nb:
        return 1.0
    ca = na.replace(" ", "")
    cb = nb.replace(" ", "")
    if ca == cb:
        return 0.98

    toks_a = na.split()
    toks_b = nb.split()
    # Tek harfli Turkce Iddaa/Nesine kisaltmasi acilimi (or. 'B. Dortmund' <-> 'Borussia Dortmund', 'E. Frankfurt' <-> 'Eintracht Frankfurt')
    if len(toks_a) >= 2 and len(toks_b) >= 2:
        if len(toks_a[0]) == 1 and len(toks_b[0]) > 1 and toks_b[0].startswith(toks_a[0]):
            toks_a = [toks_b[0]] + toks_a[1:]
        elif len(toks_b[0]) == 1 and len(toks_a[0]) > 1 and toks_a[0].startswith(toks_b[0]):
            toks_b = [toks_a[0]] + toks_b[1:]
    mod_a = {t for t in toks_a if t in _SHARED_CLUB_MODIFIERS}
    mod_b = {t for t in toks_b if t in _SHARED_CLUB_MODIFIERS}
    dist_a = [t for t in toks_a if t not in _SHARED_CLUB_MODIFIERS]
    dist_b = [t for t in toks_b if t not in _SHARED_CLUB_MODIFIERS]

    # Kilit 1: Ayni sehirde celisen kulup ekleri (Real Madrid vs Atletico Madrid, Man United vs Man City)
    if mod_a and mod_b and mod_a.isdisjoint(mod_b):
        return 0.0

    # Kilit 2: Bir tarafta ayirt edici kelime varken digerinde hic yoksa (Inter vs Inter Miami, Sporting vs Sporting Gijon)
    if bool(dist_a) != bool(dist_b):
        return 0.25

    if not dist_a and not dist_b:
        return round(SequenceMatcher(None, na, nb).ratio(), 3)

    def _tok_sim(x, y):
        if x == y:
            return 1.0
        if min(len(x), len(y)) >= 5 and (x in y or y in x):
            return 0.90
        return SequenceMatcher(None, x, y).ratio()

    scores_a = [max(_tok_sim(a, b) for b in dist_b) for a in dist_a]
    scores_b = [max(_tok_sim(b, a) for a in dist_a) for b in dist_b]
    best_dist = max(max(scores_a), max(scores_b))
    avg_dist = (sum(scores_a) / len(scores_a) + sum(scores_b) / len(scores_b)) / 2.0

    # Kilit 3: Ayirt edici cekirdek kelimeler gercekten benzesmiyorsa (avila vs murcia, madrid vs betis) kesin reddet!
    if best_dist < 0.78:
        return round(min(0.45, avg_dist), 3)

    mod_pen = 0.0
    if bool(mod_a) != bool(mod_b):
        extra_mods = (mod_a ^ mod_b)
        mod_pen = 0.28 if (extra_mods & _CRITICAL_DISAMBIGUATORS) else 0.05

    full_seq = SequenceMatcher(None, na, nb).ratio()
    combined = (0.65 * avg_dist) + (0.20 * best_dist) + (0.15 * full_seq) - mod_pen
    return round(max(0.0, min(1.0, combined)), 3)


_NON_FT_OU_KEYWORDS = (
    "ilk", "1.y", "1. y", "2.y", "2. y", "ikinci", "iy ", " iy",
    "ev ", "dep", "ev sahibi", "deplasman", "takim", "takım",
    "korner", "kart", "ofsayt", "faul", "sut", "şut",
)


def _poisson_cdf_total(lam, max_k):
    s = 0.0
    for k in range(max_k + 1):
        s += (math.exp(-lam) * (lam ** k)) / math.factorial(k)
    return max(0.001, min(0.999, s))


def _solve_lambda_from_prob(target_prob, is_over, k_line):
    # P(X >= k_line) = target_prob (is_over=True) veya P(X <= k_line) = target_prob (is_over=False)
    lo, hi = 0.4, 6.0
    for _ in range(28):
        mid = (lo + hi) / 2.0
        p = (1.0 - _poisson_cdf_total(mid, k_line - 1)) if is_over else _poisson_cdf_total(mid, k_line)
        if (is_over and p < target_prob) or ((not is_over) and p > target_prob):
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2.0


def _sanitize_market_odds(odds):
    """
    1) Legalde acilmayan olu cifte sanslari (<1.12) temizler; suni 1.02 uretmez.
    2) 1.5 Ust / 2.5 Alt-Ust / 3.5 Alt arasindaki matematiksel Poisson tutarliligini dogrular;
       yanlis marketten (or. IY 1.5 veya Takim 1.5) sizan sahte oranlari (or. 1.07 yerine 1.35) eler!
    """
    # 1) Cifte Sans Uclu Kilit (Kilit 2): Ana Mac Sonucu (MS1/MSX/MS2) acik degilse 1X/X2 tamamen KAPALI!
    has_full_1x2 = ("ms1" in odds and "msx" in odds and "ms2" in odds)
    if not has_full_1x2:
        odds.pop("dc1x", None)
        odds.pop("dcx2", None)
    else:
        # Cifte Sans olu oran korumasi (yasal bultende acilmayan <1.12 cifte sansi asla uretme/tutma)
        if "dc1x" in odds and odds["dc1x"] < 1.12:
            odds.pop("dc1x", None)
        if "dcx2" in odds and odds["dcx2"] < 1.12:
            odds.pop("dcx2", None)

        derived_1x = round((1.0 / ((1.0 / odds["ms1"]) + (1.0 / odds["msx"]))), 2)
        if "dc1x" not in odds or odds["dc1x"] >= odds["ms1"] or odds["dc1x"] > derived_1x + 0.12:
            cand_1x = min(round(odds["ms1"] - 0.04, 2), derived_1x)
            if cand_1x >= 1.12:
                odds["dc1x"] = cand_1x
            else:
                odds.pop("dc1x", None)

        derived_x2 = round((1.0 / ((1.0 / odds["ms2"]) + (1.0 / odds["msx"]))), 2)
        if "dcx2" not in odds or odds["dcx2"] >= odds["ms2"] or odds["dcx2"] > derived_x2 + 0.12:
            cand_x2 = min(round(odds["ms2"] - 0.04, 2), derived_x2)
            if cand_x2 >= 1.12:
                odds["dcx2"] = cand_x2
            else:
                odds.pop("dcx2", None)

    # 2) Temel siralama tutarliligi + sahte 2.5 Alt (<1.26) korumasi
    if "under25" in odds and odds["under25"] < 1.26:
        # 1.14 / 1.20 gibi degerler gercek 2.5 Alt degil, 3.5 Alt sizintisidir
        odds.pop("under25", None)
        odds.pop("over25", None)
    if "under35" in odds and "under25" in odds and odds["under35"] >= odds["under25"]:
        odds.pop("under35", None)
    if "over15" in odds and "over25" in odds and odds["over15"] >= odds["over25"]:
        odds.pop("over15", None)
    if "ms1_over15" in odds and "ms1" in odds and odds["ms1_over15"] <= odds["ms1"]:
        odds.pop("ms1_over15", None)
    if "ms2_over15" in odds and "ms2" in odds and odds["ms2_over15"] <= odds["ms2"]:
        odds.pop("ms2_over15", None)
    if "ms1_over25" in odds:
        if ("ms1" in odds and odds["ms1_over25"] <= odds["ms1"]) or ("over25" in odds and odds["ms1_over25"] <= odds["over25"]):
            odds.pop("ms1_over25", None)
    if "ms2_over25" in odds:
        if ("ms2" in odds and odds["ms2_over25"] <= odds["ms2"]) or ("over25" in odds and odds["ms2_over25"] <= odds["over25"]):
            odds.pop("ms2_over25", None)
    if "ms1_under35" in odds:
        if ("ms1" in odds and odds["ms1_under35"] <= odds["ms1"]) or ("under35" in odds and odds["ms1_under35"] <= odds["under35"]):
            odds.pop("ms1_under35", None)
    if "ms2_under35" in odds:
        if ("ms2" in odds and odds["ms2_under35"] <= odds["ms2"]) or ("under35" in odds and odds["ms2_under35"] <= odds["under35"]):
            odds.pop("ms2_under35", None)
    if "ms1_under45" in odds:
        if "ms1" in odds and odds["ms1_under45"] <= odds["ms1"]:
            odds.pop("ms1_under45", None)
    if "ms2_under45" in odds:
        if "ms2" in odds and odds["ms2_under45"] <= odds["ms2"]:
            odds.pop("ms2_under45", None)
    if "ms1_under35" in odds and "ms1_under45" in odds and odds["ms1_under35"] < odds["ms1_under45"]:
        odds.pop("ms1_under35", None)
    if "ms2_under35" in odds and "ms2_under45" in odds and odds["ms2_under35"] < odds["ms2_under45"]:
        odds.pop("ms2_under35", None)

    # 3) Poisson capraz-market tutarlilik dogrulamasi (sahte 1.5 Ust / 3.5 Alt oranlarini yakalar!)
    lam_mkt = None
    if "over25" in odds and "under25" in odds:
        inv_o = 1.0 / odds["over25"]
        inv_u = 1.0 / odds["under25"]
        p_o25_true = max(0.08, min(0.92, inv_o / (inv_o + inv_u)))
        lam_mkt = _solve_lambda_from_prob(p_o25_true, is_over=True, k_line=3)
    elif "over25" in odds:
        p_o25_true = max(0.10, min(0.90, IDDAA_PAYOUT_FOR_IMPLIED / odds["over25"]))
        lam_mkt = _solve_lambda_from_prob(p_o25_true, is_over=True, k_line=3)
    elif "under35" in odds:
        p_u35_true = max(0.25, min(0.94, IDDAA_PAYOUT_FOR_IMPLIED / odds["under35"]))
        lam_mkt = _solve_lambda_from_prob(p_u35_true, is_over=False, k_line=3)

    if lam_mkt is not None:
        if "over15" in odds:
            p_o15_exp = 1.0 - _poisson_cdf_total(lam_mkt, 1)
            exp_o15 = max(1.01, IDDAA_PAYOUT_FOR_IMPLIED / p_o15_exp)
            # Gercek mac sonu 1.5 Ust, 2.5/3.5 piyasasinin ima ettigi orandan en fazla +0.11 sapabilir
            if odds["over15"] > exp_o15 + 0.11 or odds["over15"] < max(1.01, exp_o15 - 0.16):
                odds.pop("over15", None)
        if "under35" in odds and ("over25" in odds or "under25" in odds):
            p_u35_exp = _poisson_cdf_total(lam_mkt, 3)
            exp_u35 = max(1.01, IDDAA_PAYOUT_FOR_IMPLIED / p_u35_exp)
            if odds["under35"] > exp_u35 + 0.18 or odds["under35"] < max(1.01, exp_u35 - 0.16):
                odds.pop("under35", None)

    return odds


def _parse_iddaa_events(events):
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
        exact_keys = set()
        for m in markets_raw:
            if not isinstance(m, dict):
                continue
            mt = m.get("t")
            mst = m.get("st")
            mname = str(m.get("n") or m.get("mn") or "").strip().lower()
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

            is_no_sov = sov in ("", "0", "0.0", "0.00", "null", "none")

            if mt == 1 and is_no_sov and (mst in (None, 1, "1", 0, "0")) and "1x2" not in exact_keys and not any(kw in mname for kw in _NON_FT_OU_KEYWORDS):
                # Kismi/kapali 1-X-2 korumasi (or. Real Avila 17.60 / X 12.50 / 2 kapali '-'):
                # Sadece gercekten acik olan secenekleri yaz; kapali tarafi asla baska mactan doldurma!
                o1 = by_name.get("1") or by_no.get("1")
                ox = by_name.get("0") or by_name.get("x") or by_no.get("2")
                o2 = by_name.get("2") or by_no.get("3")
                if o1 and ox and o2:
                    odds["ms1"], odds["msx"], odds["ms2"] = round(o1, 2), round(ox, 2), round(o2, 2)
                    exact_keys.add("1x2")
                elif len(ordered_odds) >= 1 and (o1 or ox or o2):
                    if o1:
                        odds["ms1"] = round(o1, 2)
                    if ox:
                        odds["msx"] = round(ox, 2)
                    if o2:
                        odds["ms2"] = round(o2, 2)
                    exact_keys.add("1x2")
                    exact_keys.add("1x2_partial")
            elif (
                is_no_sov
                and len(ordered_odds) == 3
                and "dc1x" not in odds
                and not any(kw in mname for kw in _NON_FT_OU_KEYWORDS)
                and (("1-0" in by_name and "0-2" in by_name) or ("1x" in by_name and "x2" in by_name))
            ):
                # Kilit 1: Tek basina mt==2 koduna guvenme; yalnizca gercek 1-0/0-2 (veya 1x/x2) etiketlerini kabul et!
                o1x = by_name.get("1-0") or by_name.get("1x")
                o12 = by_name.get("1-2") or by_name.get("12")
                ox2 = by_name.get("0-2") or by_name.get("x2")
                if o1x and o1x >= 1.12:
                    odds["dc1x"] = round(o1x, 2)
                if o12 and o12 >= 1.12:
                    odds["dc12"] = round(o12, 2)
                if ox2 and ox2 >= 1.12:
                    odds["dcx2"] = round(ox2, 2)
            elif len(ordered_odds) == 2 and is_no_sov and (mt == 89 or mst == 89):
                oy = by_name.get("var") or by_no.get("1") or ordered_odds[0][1]
                on = by_name.get("yok") or by_no.get("2") or ordered_odds[1][1]
                if oy:
                    odds["btts_yes"] = round(oy, 2)
                if on:
                    odds["btts_no"] = round(on, 2)
                if oy or on:
                    exact_keys.add("btts")
            elif len(ordered_odds) == 2 and is_no_sov and "btts" not in exact_keys and "btts_yes" not in odds and ("var" in by_name and "yok" in by_name):
                if not any(kw in mname for kw in _NON_FT_OU_KEYWORDS):
                    oy = by_name.get("var") or by_no.get("1") or ordered_odds[0][1]
                    on = by_name.get("yok") or by_no.get("2") or ordered_odds[1][1]
                    if oy:
                        odds["btts_yes"] = round(oy, 2)
                    if on:
                        odds["btts_no"] = round(on, 2)
            elif len(ordered_odds) == 2 and ("alt" in by_name or "üst" in by_name or "ust" in by_name):
                o_alt = by_name.get("alt") or ordered_odds[0][1]
                o_ust = by_name.get("üst") or by_name.get("ust") or ordered_odds[1][1]
                is_non_ft = any(kw in mname for kw in _NON_FT_OU_KEYWORDS)

                # v8.17 KRITIK DUZELTME: Iddaa'da mt==101 tum gol bantlarini (1.5/2.5/3.5/4.5) sov ile tasiyabilir!
                # Bu yuzden mt==101'i asla sov kontrolsuz 2.5 Alt/Ust olarak yazma; 1.5 ve 3.5'i dogru hedefe yonlendir!
                if not is_non_ft:
                    if (mt == 102 or mst == 102) and (is_no_sov or sov in ("1.5", "1.50")):
                        if o_ust and o_alt >= 2.00 and o_alt > o_ust:
                            odds["over15"] = round(o_ust, 2)
                            exact_keys.add("over15")
                    elif (mt == 103 or mst == 103) and (is_no_sov or sov in ("3.5", "3.50")):
                        if o_alt and o_ust >= 1.65 and o_ust > o_alt:
                            odds["under35"] = round(o_alt, 2)
                            exact_keys.add("under35")
                    elif mt == 101 or mst == 101:
                        if sov in ("1.5", "1.50"):
                            if o_ust and o_alt >= 2.00 and o_alt > o_ust:
                                odds["over15"] = round(o_ust, 2)
                                exact_keys.add("over15")
                        elif sov in ("3.5", "3.50"):
                            if o_alt and o_ust >= 1.65 and o_ust > o_alt:
                                odds["under35"] = round(o_alt, 2)
                                exact_keys.add("under35")
                        elif is_no_sov or sov in ("2.5", "2.50"):
                            # Gercek 2.5 Alt/Ust: 3.5 Alt (@1.14 / @1.20) sizmasina karsi taban koruma!
                            if o_alt and o_ust and o_alt >= 1.26 and o_ust >= 1.15:
                                odds["under25"] = round(o_alt, 2)
                                odds["over25"] = round(o_ust, 2)
                                exact_keys.add("over25")
                    elif sov in ("2.5", "2.50") and "over25" not in exact_keys and "over25" not in odds:
                        if o_alt and o_ust and 1.26 <= o_alt <= 3.10 and 1.25 <= o_ust <= 3.10:
                            odds["under25"] = round(o_alt, 2)
                            odds["over25"] = round(o_ust, 2)
            # 5) Mac Sonucu & Alt/Ust kombine marketleri (1.5/2.5 Ust + 3.5/4.5 Alt — yalnizca bultende dogrudan aciksa al)
            elif len(ordered_odds) >= 4 and not any(kw in mname for kw in _NON_FT_OU_KEYWORDS):
                if sov in ("1.5", "1.50", "2.5", "2.50"):
                    is_25 = sov in ("2.5", "2.50")
                    k1_target = "ms1_over25" if is_25 else "ms1_over15"
                    k2_target = "ms2_over25" if is_25 else "ms2_over15"
                    for k_name, ov in by_name.items():
                        kn = k_name.replace(" ", "")
                        if kn in ("1veüst", "1veust", "1&üst", "1&ust", "1/üst", "1/ust", "ms1veüst", "ms1veust") and k1_target not in odds:
                            odds[k1_target] = round(ov, 2)
                        elif kn in ("2veüst", "2veust", "2&üst", "2&ust", "2/üst", "2/ust", "ms2veüst", "ms2veust") and k2_target not in odds:
                            odds[k2_target] = round(ov, 2)
                elif sov in ("3.5", "3.50", "4.5", "4.50"):
                    is_45 = sov in ("4.5", "4.50")
                    k1_target = "ms1_under45" if is_45 else "ms1_under35"
                    k2_target = "ms2_under45" if is_45 else "ms2_under35"
                    for k_name, ov in by_name.items():
                        kn = k_name.replace(" ", "")
                        if kn in ("1vealt", "1&alt", "1/alt", "ms1vealt", "1-alt") and k1_target not in odds:
                            odds[k1_target] = round(ov, 2)
                        elif kn in ("2vealt", "2&alt", "2/alt", "ms2vealt", "2-alt") and k2_target not in odds:
                            odds[k2_target] = round(ov, 2)
                elif is_no_sov:
                    # Bazi bultenlerde gol bandi sov yerine secenek adinin icinde gelir (or. '1 ve 3.5 alt', '1 ve 4.5 alt', '1 ve 2.5 üst')
                    for k_name, ov in by_name.items():
                        kn = k_name.replace(",", ".").replace(" ", "")
                        if kn in ("1ve2.5üst", "1ve2.5ust", "1&2.5üst", "1&2.5ust", "ms1ve2.5üst", "ms1ve2.5ust") and "ms1_over25" not in odds:
                            odds["ms1_over25"] = round(ov, 2)
                        elif kn in ("2ve2.5üst", "2ve2.5ust", "2&2.5üst", "2&2.5ust", "ms2ve2.5üst", "ms2ve2.5ust") and "ms2_over25" not in odds:
                            odds["ms2_over25"] = round(ov, 2)
                        elif kn in ("1ve3.5alt", "1&3.5alt", "1/3.5alt", "ms1ve3.5alt") and "ms1_under35" not in odds:
                            odds["ms1_under35"] = round(ov, 2)
                        elif kn in ("2ve3.5alt", "2&3.5alt", "2/3.5alt", "ms2ve3.5alt") and "ms2_under35" not in odds:
                            odds["ms2_under35"] = round(ov, 2)
                        elif kn in ("1ve4.5alt", "1&4.5alt", "1/4.5alt", "ms1ve4.5alt") and "ms1_under45" not in odds:
                            odds["ms1_under45"] = round(ov, 2)
                        elif kn in ("2ve4.5alt", "2&4.5alt", "2/4.5alt", "ms2ve4.5alt") and "ms2_under45" not in odds:
                            odds["ms2_under45"] = round(ov, 2)

        _sanitize_market_odds(odds)
        if odds:
            parsed.append({
                "home": hn, "away": an, "ts": ts, "odds": odds, "src": "iddaa",
                "btts_exact": ("btts" in exact_keys),
                "exact_keys": exact_keys,
            })

    return parsed


def _parse_nesine_ts(ev):
    d_str = str(ev.get("D") or ev.get("ED") or "").strip()
    t_str = str(ev.get("T") or ev.get("ET") or "").strip()
    if d_str and t_str and "." in d_str and ":" in t_str:
        try:
            dd, mm, yyyy = [int(x) for x in d_str.split(".")[:3]]
            hh, mn = [int(x) for x in t_str.split(":")[:2]]
            return int(datetime(yyyy, mm, dd, hh, mn, tzinfo=TR_TZ).timestamp())
        except Exception:
            pass
    return 0


def _parse_nesine_events(sg_obj):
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
        ev_ts = _parse_nesine_ts(ev)

        ma = ev.get("MA") or []
        odds = {}
        exact_keys = set()
        for m in ma:
            if not isinstance(m, dict):
                continue
            mtid = m.get("MTID")
            oca = m.get("OCA") or []
            if not oca:
                continue

            # Nesine'de YALNIZCA kesin tam mac sonu MTID kodlarini kabul et (IY / Takim alt-ust sizmasini engeller!)
            if mtid == 1 and len(oca) == 3:
                v0 = safe_float(oca[0].get("O"), 0.0)
                v1 = safe_float(oca[1].get("O"), 0.0)
                v2 = safe_float(oca[2].get("O"), 0.0)
                ok0 = 1.01 <= v0 <= 35.0
                ok1 = 1.01 <= v1 <= 35.0
                ok2 = 1.01 <= v2 <= 35.0
                if ok0 and ok1 and ok2:
                    odds["ms1"], odds["msx"], odds["ms2"] = round(v0, 2), round(v1, 2), round(v2, 2)
                    exact_keys.add("1x2")
                elif ok0 or ok1 or ok2:
                    if ok0:
                        odds["ms1"] = round(v0, 2)
                    if ok1:
                        odds["msx"] = round(v1, 2)
                    if ok2:
                        odds["ms2"] = round(v2, 2)
                    exact_keys.add("1x2")
                    exact_keys.add("1x2_partial")
                continue

            vals = [safe_float(o.get("O"), 0.0) for o in oca]
            if not vals or any(v < 1.01 or v > 35.0 for v in vals):
                continue

            if False:
                pass
            elif mtid == 2 and len(vals) == 3:
                if vals[0] >= 1.12:
                    odds["dc1x"] = round(vals[0], 2)
                if vals[1] >= 1.12:
                    odds["dc12"] = round(vals[1], 2)
                if vals[2] >= 1.12:
                    odds["dcx2"] = round(vals[2], 2)
            elif mtid == 89 and len(vals) == 2:
                odds["btts_yes"], odds["btts_no"] = round(vals[0], 2), round(vals[1], 2)
                exact_keys.add("btts")
            elif mtid == 101 and len(vals) == 2:
                n_sov = str(m.get("SOV") or m.get("sov") or "").replace(",", ".").strip()
                if n_sov in ("1.5", "1.50"):
                    if vals[0] >= 2.00 and vals[0] > vals[1]:
                        odds["over15"] = round(vals[1], 2)
                        exact_keys.add("over15")
                elif n_sov in ("3.5", "3.50"):
                    if vals[1] >= 1.65 and vals[1] > vals[0]:
                        odds["under35"] = round(vals[0], 2)
                        exact_keys.add("under35")
                elif n_sov in ("", "0", "0.0", "2.5", "2.50"):
                    if vals[0] >= 1.26 and vals[1] >= 1.15:
                        odds["under25"], odds["over25"] = round(vals[0], 2), round(vals[1], 2)
                        exact_keys.add("over25")
            elif mtid == 102 and len(vals) == 2:
                if vals[0] >= 2.00 and vals[0] > vals[1]:
                    odds["over15"] = round(vals[1], 2)
                    exact_keys.add("over15")
            elif mtid == 103 and len(vals) == 2:
                if vals[1] >= 1.65 and vals[1] > vals[0]:
                    odds["under35"] = round(vals[0], 2)
                    exact_keys.add("under35")

        _sanitize_market_odds(odds)
        if odds:
            parsed.append({
                "home": hn, "away": an, "ts": ev_ts, "odds": odds, "src": "nesine",
                "btts_exact": ("btts" in exact_keys),
                "exact_keys": exact_keys,
            })

    return parsed


def fetch_turkish_legal_bulten():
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
    """
    Iddaa ve Nesine bultenlerinde ayni maci ayri ayri arar; ikisi de eslesirse
    eksik marketleri (or. 1.5 Ust) birbirinden tamamlar ve kesin MTID=89 KG Var
    oranina her zaman oncelik verir.
    """
    if not legal_bulten:
        return {}

    best_by_src = {}
    score_by_src = {}

    for item in legal_bulten:
        has_ts = bool(kickoff_ts and item.get("ts"))
        if has_ts and abs(kickoff_ts - item["ts"]) > 7200:
            continue
        sh = team_similarity(home_name, item["home"])
        min_side = 0.75 if has_ts else 0.85
        if sh < min_side:
            continue
        sa = team_similarity(away_name, item["away"])
        if sa < min_side:
            continue
        avg_s = (sh + sa) / 2.0
        min_avg = 0.80 if has_ts else 0.88
        if avg_s < min_avg:
            continue
        # Eslesme dogrulugu her zaman market zenginliginden once gelir!
        richness = min(0.015, len(item["odds"]) * 0.0015)
        total_s = avg_s + richness
        src_key = item.get("src") or "iddaa"
        if total_s > score_by_src.get(src_key, 0.0):
            score_by_src[src_key] = total_s
            best_by_src[src_key] = item

    if not best_by_src:
        return {}

    ordered_srcs = sorted(best_by_src.keys(), key=lambda s: score_by_src[s], reverse=True)
    primary = best_by_src[ordered_srcs[0]]
    merged = dict(primary["odds"])
    merged_exact = set(primary.get("exact_keys") or ())
    if primary.get("btts_exact"):
        merged_exact.add("btts")

    for sec_src in ordered_srcs[1:]:
        sec = best_by_src[sec_src]
        # Capraz-mac birlestirme korumasi: ikinci kaynak da birincil macla ayni iki takim olmali!
        if team_similarity(primary["home"], sec["home"]) < 0.82 or team_similarity(primary["away"], sec["away"]) < 0.82:
            continue
        sec_odds = sec["odds"]
        sec_exact = set(sec.get("exact_keys") or ())
        if sec.get("btts_exact"):
            sec_exact.add("btts")

        # Kesin MTID kodlu (btts/over15/over25/under35) marketler fallback degerleri her zaman duzeltir
        for ek, fields in (
            ("btts", ("btts_yes", "btts_no")),
            ("over15", ("over15",)),
            ("over25", ("over25", "under25")),
            ("under35", ("under35",)),
        ):
            if ek in sec_exact and ek not in merged_exact:
                for fk in fields:
                    if fk in sec_odds:
                        merged[fk] = sec_odds[fk]
                merged_exact.add(ek)

        for k, v in sec_odds.items():
            # Birincil kaynakta 1-X-2 kismi/kapali (or. MS 2 = '-') ise diger kaynaktan 1-X-2 doldurma!
            if "1x2_partial" in merged_exact and k in ("ms1", "msx", "ms2"):
                continue
            if k not in merged:
                merged[k] = v

    return _sanitize_market_odds(merged)


# =============================================================================
# FIKSTUR YOGUNLUGU & AVRUPA / KUPA ROTASYON TESPITI (En Fazla 2 API Istegi)
# =============================================================================
def detect_congested_teams(now_tr, api_key, prefetched_by_date=None):
    """
    Bugunun yakinindaki Sali/Carsamba/Persembe gunlerine bakarak UEFA veya kupa maci olan
    takimlari bulur. Ucretsiz planda (limit <= 100) yalnizca erisilebilen +/- 1 gunu kontrol
    eder (bosa kredi yakmaz); onbellekte varsa 0 ek kredi harcar.
    """
    prefetched_by_date = prefetched_by_date or {}
    if API_QUOTA["remaining"] is not None and API_QUOTA["remaining"] < 45:
        return {}

    wd = now_tr.weekday()
    if wd in (1, 2, 3):
        return {}

    is_free_plan = (API_QUOTA.get("limit") or 100) <= 100
    deltas_to_try = (1, -1) if is_free_plan else (2, 3, -3, -2, 1, -1)
    probe_offsets = []
    for delta in deltas_to_try:
        d = now_tr + timedelta(days=delta)
        if d.weekday() in (1, 2, 3):
            probe_offsets.append((delta, d.strftime("%Y-%m-%d")))
        if len(probe_offsets) >= 2:
            break

    congested = {}
    for delta, d_iso in probe_offsets:
        fx_list = prefetched_by_date.get(d_iso)
        if fx_list is None:
            fx_list = api_get("/fixtures", {"date": d_iso, "timezone": "Europe/Istanbul"}, api_key)
            prefetched_by_date[d_iso] = fx_list or []
        tag = f"Avrupa/Kupa ({'+' if delta > 0 else ''}{delta}g)"
        for fx in fx_list:
            lid = (fx.get("league") or {}).get("id")
            if lid not in UEFA_AND_CUP_LEAGUES:
                continue
            tm = fx.get("teams") or {}
            hid = (tm.get("home") or {}).get("id")
            aid = (tm.get("away") or {}).get("id")
            lname = (fx.get("league") or {}).get("name", "Kupa")
            note = f"{lname} ({'+' if delta > 0 else ''}{delta} gün)"
            if hid and hid not in congested:
                congested[hid] = note
            if aid and aid not in congested:
                congested[aid] = note

    if congested:
        print(f"[ROTASYON] {len(congested)} takim yakin Avrupa/Kupa takviminde tespit edildi.")
    return congested




# =============================================================================
# v11.5 GERCEK YORGUNLUK (DINLENME GUNU) + PUAN DURUMU (MOTIVASYON) + KARNE KALIBRASYONU
# =============================================================================
def _rest_days_val(entry):
    if entry is None:
        return None
    if isinstance(entry, dict):
        return entry.get("days")
    return entry


def _rest_is_away_trip(entry):
    return isinstance(entry, dict) and bool(entry.get("was_away"))


def _format_rest_note(h_entry, a_entry):
    hd = _rest_days_val(h_entry)
    ad = _rest_days_val(a_entry)
    h_tired = bool(hd and hd <= 3)
    a_tired = bool(ad and ad <= 3)

    def _tag(ent, d):
        if isinstance(ent, dict):
            if ent.get("is_uefa") and ent.get("was_away"):
                return f"{d}g önce Avrupa deplasmanı"
            if ent.get("is_uefa"):
                return f"{d}g önce Avrupa maçı"
            if ent.get("was_away"):
                return f"{d}g önce deplasman seyahati"
        return f"{d} gün önce oynadı"

    if h_tired and a_tired:
        h_s = f"{hd}g" + (" [dep/Avrupa]" if (isinstance(h_entry, dict) and h_entry.get("is_uefa") and h_entry.get("was_away")) else (" [dep]" if _rest_is_away_trip(h_entry) else ""))
        a_s = f"{ad}g" + (" [dep/Avrupa]" if (isinstance(a_entry, dict) and a_entry.get("is_uefa") and a_entry.get("was_away")) else (" [dep]" if _rest_is_away_trip(a_entry) else ""))
        return f"72 saat sıkışması (Ev {h_s} / Dep {a_s})"
    if h_tired:
        return f"Ev yorgun ({_tag(h_entry, hd)})"
    if a_tired:
        return f"Dep yorgun ({_tag(a_entry, ad)})"
    return None


def detect_team_rest_days(now_tr, api_key, prefetched_by_date=None):
    """
    v11.5 GERCEK YORGUNLUK & SEYAHAT TAKIBI (0 Ek Kredi):
    Son 3 gunde (-1, -2, -3 gun) mac oynayan tum takimlari tespit ederek kac gun
    dinlendiklerini, son macin deplasman seyahati olup olmadigini ve UEFA yuku tasiyip
    tasimadigini cikarir.
    """
    prefetched_by_date = prefetched_by_date or {}
    rest_info = {}

    is_free_plan = (API_QUOTA.get("limit") or 100) <= 100
    deltas_rest = (1,) if is_free_plan else (1, 2, 3)
    for delta in deltas_rest:
        d_iso = (now_tr - timedelta(days=delta)).strftime("%Y-%m-%d")
        fx_list = prefetched_by_date.get(d_iso)
        if fx_list is None:
            if API_QUOTA["remaining"] is not None and API_QUOTA["remaining"] < 38:
                continue
            fx_list = api_get("/fixtures", {"date": d_iso, "timezone": "Europe/Istanbul"}, api_key)
            prefetched_by_date[d_iso] = fx_list or []

        for fx in (fx_list or []):
            st = ((fx.get("fixture") or {}).get("status") or {}).get("short")
            if st in ("PST", "CANC", "ABD", "NS", "TBD"):
                continue
            lid = (fx.get("league") or {}).get("id")
            is_uefa = lid in UEFA_COMPETITIONS
            tm = fx.get("teams") or {}
            hid = (tm.get("home") or {}).get("id")
            aid = (tm.get("away") or {}).get("id")
            if hid and (hid not in rest_info or delta < rest_info[hid]["days"]):
                rest_info[hid] = {"days": delta, "was_away": False, "is_uefa": is_uefa}
            if aid and (aid not in rest_info or delta < rest_info[aid]["days"]):
                rest_info[aid] = {"days": delta, "was_away": True, "is_uefa": is_uefa}

    if rest_info:
        away_cnt = sum(1 for v in rest_info.values() if v.get("was_away"))
        print(f"[YORGUNLUK] Son 72 saatte mac oynayan {len(rest_info)} takim tespit edildi ({away_cnt} deplasman seyahati donusu).")
    return rest_info




def filter_stale_finished_upcoming(upcoming, now_tr, prefetched_by_date):
    """
    v11.5 BITMIS / BAYAT MAC KILIDI (0 Ek API Kredisi):
    API-Football bazen dun gece oynanip biten (or. Benfica B - Sporting CP B MS 3-1)
    maclari ertesi gunun fiksturunde halihazirda 'NS' gibi gosterebilir.
    Son 48 saatte (-2g, -1g, bugun) bitmis veya baslamis tum fiksturleri kontrol ederek:
      1) Ayni fixture_id veya ayni (ev, deplasman) cifti son 48 saatte bittiyse eler.
      2) Iki takimdan herhangi biri 36 saat icinde resmi mac bitirdiyse (hayalet/ertelenmis kayit) eler.
    """
    if not upcoming or not prefetched_by_date:
        return upcoming

    finished_statuses = {"FT", "AET", "PEN", "1H", "HT", "2H", "ET", "BT", "P", "LIVE"}
    finished_fids = set()
    finished_id_pairs = set()
    finished_name_pairs = set()
    team_finish_ts = defaultdict(list)

    for delta in (0, 1, 2):
        d_iso = (now_tr - timedelta(days=delta)).strftime("%Y-%m-%d")
        for fx in (prefetched_by_date.get(d_iso) or []):
            st = ((fx.get("fixture") or {}).get("status") or {}).get("short")
            if st not in finished_statuses:
                continue
            fid = (fx.get("fixture") or {}).get("id")
            f_ts = (fx.get("fixture") or {}).get("timestamp") or 0
            tm = fx.get("teams") or {}
            hid = (tm.get("home") or {}).get("id")
            aid = (tm.get("away") or {}).get("id")
            hn = normalize_team_name((tm.get("home") or {}).get("name", ""))
            an = normalize_team_name((tm.get("away") or {}).get("name", ""))
            if fid:
                finished_fids.add(fid)
            if hid and aid:
                finished_id_pairs.add((hid, aid))
                finished_id_pairs.add((aid, hid))
            if hn and an:
                finished_name_pairs.add((hn, an))
                finished_name_pairs.add((an, hn))
            if f_ts:
                if hid:
                    team_finish_ts[hid].append(f_ts)
                if aid:
                    team_finish_ts[aid].append(f_ts)

    cleaned = []
    dropped = []
    for fx in upcoming:
        fid = (fx.get("fixture") or {}).get("id")
        k_ts = (fx.get("fixture") or {}).get("timestamp") or 0
        tm = fx.get("teams") or {}
        hid = (tm.get("home") or {}).get("id")
        aid = (tm.get("away") or {}).get("id")
        h_raw = (tm.get("home") or {}).get("name", "")
        a_raw = (tm.get("away") or {}).get("name", "")
        hn = normalize_team_name(h_raw)
        an = normalize_team_name(a_raw)

        is_stale = False
        if fid and fid in finished_fids:
            is_stale = True
        elif hid and aid and (hid, aid) in finished_id_pairs:
            is_stale = True
        elif hn and an and (hn, an) in finished_name_pairs:
            is_stale = True
        elif k_ts:
            for tid in (hid, aid):
                if tid and tid in team_finish_ts:
                    if any(abs(k_ts - fts) < 36 * 3600 for fts in team_finish_ts[tid]):
                        is_stale = True
                        break

        if is_stale:
            dropped.append(f"{h_raw} - {a_raw}")
        else:
            cleaned.append(fx)

    if dropped:
        print(f"[BAYAT MAC KILIDI] Son 36-48 saatte oynanip bitmis {len(dropped)} hayalet mac elendi: {', '.join(dropped[:6])}")
    return cleaned


def _classify_team_motivation(rank, total_teams, points, played, top_pts, rel_pts, playoff_pts):
    """Lig siralamasi ve puan farkina gore psikolojik hedef baskisini siniflandirir."""
    if not rank or not total_teams or total_teams < 8 or played < 6:
        return "normal", f"#{rank}"
    pts_to_top = max(0, top_pts - points) if top_pts is not None else 99
    pts_above_rel = (points - rel_pts) if rel_pts is not None else 99
    pts_to_playoff = max(0, playoff_pts - points) if playoff_pts is not None else 99

    if rank <= 3 or (played >= 10 and pts_to_top <= 6):
        return "title_race", f"#{rank} ({points}p • Zirve)"
    if rank >= max(total_teams - 3, int(total_teams * 0.80)) or (played >= 10 and pts_above_rel <= 4):
        return "relegation_fight", f"#{rank} ({points}p • Düşme Hattı)"
    if rank <= max(6, int(total_teams * 0.32)) or (played >= 10 and pts_to_playoff <= 4):
        return "euro_playoff", f"#{rank} ({points}p • Avrupa/Playoff)"
    if played >= 16 and pts_above_rel >= 8 and pts_to_playoff >= 9:
        return "midtable_safe", f"#{rank} ({points}p • Rahat Orta Sıra)"
    return "normal", f"#{rank} ({points}p)"


def fetch_standings_for_top_leagues(candidates, api_key, max_leagues=6):
    """
    Gunun en aktif 6 liginin puan tablosunu (/standings) ceker.
    Dar gunlerde (<=30 mac) kota esigi 24'e, yogun gunlerde 38'e esner.
    Her (league_id, team_id) cifti icin siralama, puan ve motivasyon etiketi dondurur.
    """
    min_q = 24 if len(candidates) <= 30 else 38
    if API_QUOTA["remaining"] is not None and API_QUOTA["remaining"] < min_q:
        print(f"[PUAN DURUMU] Kalan kota ({API_QUOTA['remaining']} < {min_q}) nedeniyle /standings atlandi.")
        return {}

    league_counts = defaultdict(int)
    league_season = {}
    for fx in candidates:
        lg = fx.get("league") or {}
        lid = lg.get("id")
        season = lg.get("season")
        if not lid or not season:
            continue
        if lid in UEFA_AND_CUP_LEAGUES or is_european_domestic_cup(fx):
            continue
        league_counts[lid] += 1
        league_season[lid] = season

    if not league_counts:
        return {}

    if (API_QUOTA.get("limit") or 100) <= 100 and all(safe_int(s, 0) >= 2025 for s in league_season.values()):
        print("[PUAN DURUMU] Ucretsiz API-Football plani 2025+ /standings verisini kapattigi icin atlandi (2 kredi korundu).")
        return {}

    top_lids = sorted(
        league_counts.keys(),
        key=lambda lid: (
            league_counts[lid],
            RADAR_FEATURED_LEAGUES.get(lid, 0) or TR_EU_TIER1_LEAGUES.get(lid, 0) or TR_EU_TIER2_LEAGUES.get(lid, 0),
        ),
        reverse=True,
    )[:max_leagues]

    standings_map = {}
    fetched_lgs = 0
    empty_streak = 0
    stop_q = 18 if len(candidates) <= 30 else 30
    for lid in top_lids:
        if API_QUOTA["remaining"] is not None and API_QUOTA["remaining"] < stop_q:
            break
        resp = api_get("/standings", {"league": lid, "season": league_season[lid]}, api_key)
        if not resp:
            empty_streak += 1
            if fetched_lgs == 0 and empty_streak >= 2:
                print("[PUAN DURUMU] Ilk 2 ligde /standings bos dondu (plan/sezon kisiti) — kalan 4 kredi korundu.")
                break
            continue
        empty_streak = 0
        fetched_lgs += 1
        try:
            lg_obj = (resp[0] or {}).get("league") or {}
            groups = lg_obj.get("standings") or []
            if not groups:
                continue
            table = groups[0] if isinstance(groups[0], list) else groups
            n_teams = len(table)
            if n_teams < 6:
                continue
            top_pts = safe_int((table[0] or {}).get("points"), 0)
            rel_idx = min(n_teams - 1, max(0, n_teams - 3))
            rel_pts = safe_int((table[rel_idx] or {}).get("points"), 0)
            po_idx = min(n_teams - 1, max(1, int(n_teams * 0.30)))
            playoff_pts = safe_int((table[po_idx] or {}).get("points"), 0)

            for row in table:
                tid = (row.get("team") or {}).get("id")
                if not tid:
                    continue
                rk = safe_int(row.get("rank"), 0)
                pts = safe_int(row.get("points"), 0)
                pl = safe_int(((row.get("all") or {}).get("played")), 0)
                gd = safe_int(row.get("goalsDiff"), 0)
                motiv, lbl = _classify_team_motivation(rk, n_teams, pts, pl, top_pts, rel_pts, playoff_pts)
                standings_map[(lid, tid)] = {
                    "rank": rk,
                    "total_teams": n_teams,
                    "points": pts,
                    "played": pl,
                    "gd": gd,
                    "motivation": motiv,
                    "label": lbl,
                }
        except Exception:
            continue

    if fetched_lgs > 0:
        print(f"[PUAN DURUMU] {fetched_lgs} aktif ligin puan tablosu & hedef baskisi yuklendi ({len(standings_map)} takim).")
    else:
        print(f"[PUAN DURUMU] Secilen {len(top_lids)} lig icin /standings verisi donmedi (sezon veya plan kisiti olabilir).")
    return standings_map


_PICK_LABEL_TO_KEY = {
    "KG Var": "btts_yes", "KG Yok": "btts_no",
    "1X Çifte Şans": "dc1x", "X2 Çifte Şans": "dcx2",
    "MS 1": "ms1", "MS 2": "ms2", "MS X": "msx",
    "1.5 Üst": "over15", "2.5 Üst": "over25", "2.5 Alt": "under25", "3.5 Alt": "under35",
    "Ev 1.5 Üst": "home_over15", "Dep 1.5 Üst": "away_over15",
    "MS 1 & 1.5 Üst": "ms1_over15", "MS 2 & 1.5 Üst": "ms2_over15",
    "MS 1 & 2.5 Üst": "ms1_over25", "MS 2 & 2.5 Üst": "ms2_over25",
    "MS 1 & 3.5 Alt": "ms1_under35", "MS 2 & 3.5 Alt": "ms2_under35",
    "MS 1 & 4.5 Alt": "ms1_under45", "MS 2 & 4.5 Alt": "ms2_under45",
}


def compute_karne_calibration(scorecard_history):
    """
    v11.5 KENDINDEN OGRENEN KARNE KALIBRASYONU (0 Kredi):
    Son 14 gundeki gecmis-karne verilerine bakarak kotu giden marketlere otomatik
    kalite freni (-2.5 .. -4.0 puan), iyi gidenlere hafif istikrar bonusu (+1.5),
    yuksek varyansli liglere ihtiyat cezasi (-2.5) hesaplar.
    """
    cal = {"market_adj": {}, "league_adj": {}}
    if not scorecard_history or not isinstance(scorecard_history, list):
        return cal

    mkt_stats = defaultdict(lambda: [0, 0])
    lg_stats = defaultdict(lambda: [0, 0])

    for day in scorecard_history[-14:]:
        if not isinstance(day, dict):
            continue
        for m in (day.get("matches") or []):
            if not isinstance(m, dict) or m.get("won") is None:
                continue
            pk = _PICK_LABEL_TO_KEY.get(str(m.get("pick") or "").strip())
            won = bool(m.get("won"))
            if pk:
                mkt_stats[pk][1] += 1
                if won:
                    mkt_stats[pk][0] += 1
            lg_name = str(m.get("league") or "").strip()
            if lg_name:
                lg_stats[lg_name][1] += 1
                if won:
                    lg_stats[lg_name][0] += 1

    notes = []
    for pk, (w, t) in mkt_stats.items():
        if t < 5:
            continue
        wr = w / t
        if wr < 0.48:
            cal["market_adj"][pk] = -4.0
            notes.append(f"{pk}({w}/{t}:-4.0)")
        elif wr < 0.56:
            cal["market_adj"][pk] = -2.5
            notes.append(f"{pk}({w}/{t}:-2.5)")
        elif t >= 6 and wr >= 0.76:
            cal["market_adj"][pk] = 1.5
            notes.append(f"{pk}({w}/{t}:+1.5)")

    for lg_name, (w, t) in lg_stats.items():
        if t < 6:
            continue
        wr = w / t
        if wr < 0.48:
            cal["league_adj"][lg_name] = -2.5
            notes.append(f"{lg_name[:14]}({w}/{t}:-2.5)")
        elif wr < 0.54:
            cal["league_adj"][lg_name] = -1.5

    if notes:
        print(f"[KARNE KALIBRASYON] Son 14 gun geri bildirimi aktif: {', '.join(notes[:8])}")
    return cal


def compute_dynamic_budget(remaining_after_fixtures, has_live_legal_odds=False):
    """
    Kalan gunluk API hakkinin durumuna gore kac mac taranacagini ve secim oncesi
    kac finalist icin sakatlik cekilecegini belirler.
    """
    total_target = SAFE1_COUPON_SIZE + SAFE2_COUPON_SIZE
    if remaining_after_fixtures is None:
        return 26, (3 if has_live_legal_odds else 10), 8

    usable = max(0, remaining_after_fixtures - 5)

    if has_live_legal_odds:
        if usable >= 55:
            inj_n = MAX_INJURY_PRECHECK  # 10 finalist secim oncesi sakatlik kontrolu
            fb_odds = 3
            preds_n = min(DEFAULT_MAX_CANDIDATES, usable - inj_n - fb_odds)
            return preds_n, fb_odds, inj_n
        elif usable >= 28:
            inj_n = min(10, total_target + 2)
            fb_odds = 2
            preds_n = max(12, usable - inj_n - fb_odds)
            return preds_n, fb_odds, inj_n
        elif usable >= 14:
            inj_n = min(6, total_target)
            preds_n = max(7, usable - inj_n)
            return preds_n, 0, inj_n
        elif usable >= 8:
            return usable, 0, 0
        else:
            return 0, 0, 0
    else:
        if usable >= 65:
            odds_n = DEFAULT_MAX_ODDS_CHECK
            inj_n = 8
            preds_n = min(DEFAULT_MAX_CANDIDATES, usable - odds_n - inj_n)
            return preds_n, odds_n, inj_n
        elif usable >= 32:
            odds_n = 10
            inj_n = total_target
            preds_n = max(12, usable - odds_n - inj_n)
            return preds_n, odds_n, inj_n
        elif usable >= 14:
            odds_n = 6
            preds_n = max(6, usable - odds_n)
            return preds_n, odds_n, 0
        elif remaining_after_fixtures >= 8:
            return max(6, remaining_after_fixtures - 2), 0, 0
        else:
            return 0, 0, 0


def evaluate_pick_outcome(pick_key, hg, ag, ht_hg=None, ht_ag=None):
    tot = hg + ag
    # Ana Marketler
    if pick_key == "ms1":
        return hg > ag
    if pick_key == "msx":
        return hg == ag
    if pick_key == "ms2":
        return ag > hg
    if pick_key == "dc1x":
        return hg >= ag
    if pick_key == "dc12":
        return hg != ag
    if pick_key == "dcx2":
        return ag >= hg
    if pick_key == "btts_yes":
        return hg >= 1 and ag >= 1
    if pick_key == "btts_no":
        return hg == 0 or ag == 0
    # Gol Marketleri
    if pick_key == "over15":
        return tot >= 2
    if pick_key == "under15":
        return tot <= 1
    if pick_key == "over25":
        return tot >= 3
    if pick_key == "under25":
        return tot <= 2
    if pick_key == "over35":
        return tot >= 4
    if pick_key == "under35":
        return tot <= 3
    if pick_key == "goals_01":
        return tot <= 1
    if pick_key == "goals_23":
        return 2 <= tot <= 3
    if pick_key == "goals_4p":
        return tot >= 4
    # Takim Gol Marketleri
    if pick_key == "home_over05":
        return hg >= 1
    if pick_key == "home_over15":
        return hg >= 2
    if pick_key == "home_over25":
        return hg >= 3
    if pick_key == "away_over05":
        return ag >= 1
    if pick_key == "away_over15":
        return ag >= 2
    if pick_key == "away_over25":
        return ag >= 3
    # Ilk Yari & Yari Kazanir Marketleri (score.halftime + 2. yari = FT - IY)
    if pick_key in ("ht_ms1", "ht_msx", "ht_ms2", "ht_over05", "ht_over15", "home_win_half", "away_win_half"):
        if ht_hg is None or ht_ag is None:
            return None
        ht_tot = ht_hg + ht_ag
        sh_hg = hg - ht_hg
        sh_ag = ag - ht_ag
        if pick_key == "ht_ms1":
            return ht_hg > ht_ag
        if pick_key == "ht_msx":
            return ht_hg == ht_ag
        if pick_key == "ht_ms2":
            return ht_ag > ht_hg
        if pick_key == "ht_over05":
            return ht_tot >= 1
        if pick_key == "ht_over15":
            return ht_tot >= 2
        if pick_key == "home_win_half":
            return (ht_hg > ht_ag) or (sh_hg > sh_ag)
        if pick_key == "away_win_half":
            return (ht_ag > ht_hg) or (sh_ag > sh_hg)
    # Kombine Marketler
    if pick_key == "over25_btts_yes":
        return tot >= 3 and hg >= 1 and ag >= 1
    if pick_key == "under25_btts_no":
        return tot <= 2 and (hg == 0 or ag == 0)
    if pick_key == "dc1x_over15":
        return hg >= ag and tot >= 2
    if pick_key == "dcx2_over15":
        return ag >= hg and tot >= 2
    if pick_key == "ms1_over15":
        return hg > ag and tot >= 2
    if pick_key == "ms2_over15":
        return ag > hg and tot >= 2
    if pick_key == "ms1_over25":
        return hg > ag and tot >= 3
    if pick_key == "ms2_over25":
        return ag > hg and tot >= 3
    if pick_key == "ms1_under35":
        return hg > ag and tot <= 3
    if pick_key == "ms2_under35":
        return ag > hg and tot <= 3
    if pick_key == "ms1_under45":
        return hg > ag and tot <= 4
    if pick_key == "ms2_under45":
        return ag > hg and tot <= 4
    return None


def _sb_rest_base(supabase_url):
    u = str(supabase_url or "").strip().rstrip("/")
    if u.endswith("/rest/v1"):
        return u
    return u + "/rest/v1"


def get_supabase_config():
    url = os.environ.get("SUPABASE_URL", "").strip() or DEFAULT_SUPABASE_URL
    key = (
        os.environ.get("SUPABASE_SERVICE_KEY", "").strip()
        or os.environ.get("SUPABASE_ANON_KEY", "").strip()
        or DEFAULT_SUPABASE_KEY
    )
    return url, key


def _sb_headers(supabase_key, extra=None):
    k = str(supabase_key or "").strip()
    hdrs = {
        "apikey": k,
        "Content-Type": "application/json",
    }
    # Yeni sb_publishable_ / sb_secret_ anahtarlari JWT degildir; Authorization sadece legacy JWT (eyJ...) icin eklenir!
    if k.startswith("eyJ"):
        hdrs["Authorization"] = f"Bearer {k}"
    if extra:
        hdrs.update(extra)
    return hdrs


def _extract_90m_score(fx):
    """Biten macin 90 dakikalik resmi skorunu (hg, ag) dondurur."""
    sc = _extract_match_scores(fx)
    return (sc[0], sc[1]) if sc is not None else None


def _extract_match_scores(fx):
    """Biten macin (hg, ag, ht_hg, ht_ag) skorlarini dondurur (90 dk Iddaa kurali + IY skoru)."""
    st = ((fx.get("fixture") or {}).get("status") or {}).get("short")
    if st not in ("FT", "AET", "PEN"):
        return None
    score_obj = fx.get("score") or {}
    ht = score_obj.get("halftime") or {}
    ht_h = ht.get("home") if isinstance(ht.get("home"), int) else None
    ht_a = ht.get("away") if isinstance(ht.get("away"), int) else None

    if st in ("AET", "PEN"):
        ft = score_obj.get("fulltime") or {}
        if isinstance(ft.get("home"), int) and isinstance(ft.get("away"), int):
            return ft["home"], ft["away"], ht_h, ht_a
    goals = fx.get("goals") or {}
    if isinstance(goals.get("home"), int) and isinstance(goals.get("away"), int):
        return goals["home"], goals["away"], ht_h, ht_a
    return None


def grade_supabase_predictions(fx_list, supabase_url, supabase_key, pending_rows=None):
    """
    Supabase'deki bekleyen ('pending') topluluk tahminlerini biten fiksturlerle
    otomatik sonuclandirir (won / lost + final_score + unit_net).
    Hem yeni sb_secret_ / sb_publishable_ hem legacy JWT anahtarlariyla tam uyumludur.
    """
    if not supabase_url or not supabase_key or not fx_list:
        return 0
    base_url = _sb_rest_base(supabase_url)
    headers = _sb_headers(supabase_key)
    patch_headers = _sb_headers(supabase_key, {"Prefer": "return=representation"})

    score_map = {}
    for fx in fx_list:
        fid = (fx.get("fixture") or {}).get("id")
        if not fid:
            continue
        sc = _extract_match_scores(fx)
        if sc is not None:
            score_map[int(fid)] = sc

    if not score_map:
        return 0

    if pending_rows is None:
        try:
            r = requests.get(
                f"{base_url}/predictions",
                headers=headers,
                params={"status": "eq.pending", "select": "id,fixture_id,match_date,pick_key,odds", "limit": "1000"},
                timeout=15,
            )
            if r.status_code != 200:
                print(f"[SUPABASE] Bekleyen tahminler okunamadi (HTTP {r.status_code}): {r.text[:160]}")
                return 0
            pending_rows = r.json() or []
        except Exception as e:
            print(f"[SUPABASE] Okuma atlandi: {e}")
            return 0

    if not pending_rows:
        return 0

    graded = 0
    matched = 0
    rls_blocked = 0
    for row in pending_rows:
        try:
            fid = int(row.get("fixture_id") or 0)
        except Exception:
            continue
        if fid not in score_map:
            continue
        matched += 1
        hg, ag, ht_hg, ht_ag = score_map[fid]
        pk = row.get("pick_key")
        won = evaluate_pick_outcome(pk, hg, ag, ht_hg, ht_ag)
        if won is None:
            continue
        odd_val = safe_float(row.get("odds"), 1.50)
        if odd_val < 1.02:
            odd_val = 1.50
        unit_net = round(odd_val - 1.0, 2) if won else -1.0
        is_half_mkt = str(pk or "").startswith("ht_") or str(pk or "").endswith("_win_half")
        score_str = f"{hg}-{ag} (İY {ht_hg}-{ht_ag})" if (is_half_mkt and ht_hg is not None and ht_ag is not None) else f"{hg}-{ag}"
        patch_body = {
            "status": "won" if won else "lost",
            "final_score": score_str,
            "unit_net": unit_net,
        }
        try:
            pr = requests.patch(
                f"{base_url}/predictions",
                headers=patch_headers,
                params={"id": f"eq.{row['id']}"},
                json=patch_body,
                timeout=12,
            )
            if pr.status_code in (200, 204):
                try:
                    updated_arr = pr.json() if pr.text else []
                except Exception:
                    updated_arr = []
                if pr.status_code == 200 and isinstance(updated_arr, list) and len(updated_arr) == 0:
                    rls_blocked += 1
                else:
                    graded += 1
            else:
                print(f"[SUPABASE HATA] Tahmin #{row.get('id')} guncellenemedi (HTTP {pr.status_code}): {pr.text[:160]}")
        except Exception as e:
            print(f"[SUPABASE HATA] Tahmin #{row.get('id')} PATCH hatasi: {e}")

    if rls_blocked > 0:
        print(f"[SUPABASE UYARI] {rls_blocked} tahminde PATCH 0 satir guncelledi — Supabase predictions tablosunda UPDATE RLS politikasi eksik olabilir!")
    if graded > 0:
        print(f"[SUPABASE] {graded}/{matched} kullanici tahmini otomatik sonuclandirildi!")
    elif matched == 0 and pending_rows:
        print(f"[SUPABASE] {len(pending_rows)} bekleyen tahminden biten mac eslesmesi cikmadi.")
    return graded


def grade_all_pending_supabase(today_iso, api_key, prefetched_by_date=None):
    """
    Supabase'de gecmis gunlerden (match_date < today_iso veya 3+ saat once baslamis)
    bekleyen ('pending') tum kullanici tahminlerini bulur; onceden cekilen fikstur varsa
    0 ekstra krediyle, yoksa gun basina sadece 1 istekle hepsini sonuclandirir.
    """
    sb_url, sb_key = get_supabase_config()
    if not sb_url or not sb_key:
        print("[SUPABASE] URL/Key tanimli degil, kullanici karnesi atlandi.")
        return 0

    prefetched_by_date = dict(prefetched_by_date or {})
    base_url = _sb_rest_base(sb_url)
    headers = _sb_headers(sb_key)

    try:
        r = requests.get(
            f"{base_url}/predictions",
            headers=headers,
            params={"status": "eq.pending", "select": "id,fixture_id,match_date,pick_key,odds,kickoff_ts", "limit": "1000"},
            timeout=15,
        )
        if r.status_code != 200:
            print(f"[SUPABASE] Bekleyen tahminler okunamadi (HTTP {r.status_code}): {r.text[:160]}")
            return 0
        all_pending = r.json() or []
    except Exception as e:
        print(f"[SUPABASE] Baglanti hatasi: {e}")
        return 0

    now_ts = int(datetime.now(TR_TZ).timestamp())
    eligible_rows = []
    dates_needed = set()
    for row in all_pending:
        mdate = str(row.get("match_date") or "").strip()
        kts = safe_int(row.get("kickoff_ts"), 0)
        is_past_day = bool(mdate and mdate < today_iso)
        is_finished_today = bool(kts and kts < (now_ts - 3 * 3600))
        if is_past_day or is_finished_today:
            eligible_rows.append(row)
            if mdate:
                dates_needed.add(mdate)

    if not eligible_rows:
        print("[SUPABASE] Gecmis gunlerden bekleyen kullanici tahmini yok.")
        return 0

    sorted_dates = sorted(dates_needed, reverse=True)[:4]
    combined_fx = []
    seen_fids = set()

    def _append_fx(lst):
        for fx in (lst or []):
            fid = (fx.get("fixture") or {}).get("id")
            if fid and fid not in seen_fids:
                seen_fids.add(fid)
                combined_fx.append(fx)

    # Oncelikle bugunun zaten cekilen fiksturleri varsa ekle (gece yarisi biten maclar icin 0 kredi)
    if today_iso in prefetched_by_date:
        _append_fx(prefetched_by_date[today_iso])

    for d_iso in sorted_dates:
        if d_iso in prefetched_by_date and prefetched_by_date[d_iso]:
            _append_fx(prefetched_by_date[d_iso])
        else:
            if API_QUOTA["remaining"] is not None and API_QUOTA["remaining"] <= 2:
                print(f"[SUPABASE] Kalan API hakki cok dusuk ({API_QUOTA['remaining']}), {d_iso} cekilemedi.")
                break
            fx_day = api_get("/fixtures", {"date": d_iso, "timezone": "Europe/Istanbul"}, api_key)
            prefetched_by_date[d_iso] = fx_day or []
            _append_fx(fx_day)

    if not combined_fx:
        print(f"[SUPABASE] {sorted_dates} tarihleri icin fikstur donmedi.")
        return 0

    return grade_supabase_predictions(combined_fx, sb_url, sb_key, pending_rows=eligible_rows)


def update_yesterday_scorecard(out_path, karne_path, today_iso, api_key):
    """
    Onceki gunun mac sonuclarini API-Football Free Plan uyumlu /fixtures?date={prev_date}
    cagrisiyla (tek kredi!) ceker, hem gecmis-karne.json dosyasina yazar hem de
    gunun-maclari.json icine gomulmek uzere dondurur.
    """
    prefetched_by_date = {}
    history = []
    if os.path.exists(karne_path):
        try:
            with open(karne_path, "r", encoding="utf-8") as f:
                history = json.load(f)
            if not isinstance(history, list):
                history = []
        except Exception:
            history = []

    prev = None
    if os.path.exists(out_path):
        try:
            with open(out_path, "r", encoding="utf-8") as f:
                prev = json.load(f)
        except Exception:
            prev = None

    # Eger gecmis-karne.json henuz git'e eklenmediyse onceki gunun-maclari.json icindeki gecmisi koru
    if not history and isinstance(prev, dict) and isinstance(prev.get("scorecard_history"), list):
        history = list(prev.get("scorecard_history") or [])

    history = [e for e in history if isinstance(e, dict) and str(e.get("date") or "") >= SCORECARD_START_DATE]
    graded_dates = {entry.get("date") for entry in history}

    if isinstance(prev, dict):
        try:
            prev_date = prev.get("date")
            prev_picks = prev.get("picks") or []
            prev_btts = prev.get("btts_picks") or ((prev.get("coupons") or {}).get("btts") or {}).get("picks") or []
            prev_radar_raw = prev.get("uefa_radar") or []
            official_fids = {p.get("fixture_id") for p in prev_picks if p.get("fixture_id")}
            btts_fids = {b.get("fixture_id") for b in prev_btts if isinstance(b, dict) and b.get("fixture_id")}
            # Resmi kuponda zaten yer alan maclari radardan tekrar ekleme (tekil kayit)
            prev_extra_radar = [
                r for r in prev_radar_raw
                if isinstance(r, dict) and r.get("fixture_id") and r.get("fixture_id") not in official_fids
            ]

            if prev_date and prev_date < SCORECARD_START_DATE:
                print(f"[KARNE] {prev_date} baslangic tarihinden ({SCORECARD_START_DATE}) once oldugu icin karneye islenmedi.")
            elif prev_date and prev_date >= SCORECARD_START_DATE and prev_date < today_iso and prev_date not in graded_dates and (prev_picks or prev_btts or prev_extra_radar):
                if API_QUOTA["remaining"] is None or API_QUOTA["remaining"] > 15:
                    target_ids = official_fids | btts_fids | {r.get("fixture_id") for r in prev_extra_radar if r.get("fixture_id")}
                    if target_ids:
                        # Free planda %100 calisan date parametresiyle onceki gunun tum biten maclarini tek istekte cek
                        fx_list = api_get("/fixtures", {"date": prev_date, "timezone": "Europe/Istanbul"}, api_key)
                        prefetched_by_date[prev_date] = fx_list or []
                        score_map = {}
                        for fx in fx_list:
                            fid = (fx.get("fixture") or {}).get("id")
                            if fid not in target_ids:
                                continue
                            st = ((fx.get("fixture") or {}).get("status") or {}).get("short")
                            goals = fx.get("goals") or {}
                            if st in ("FT", "AET", "PEN") and isinstance(goals.get("home"), int) and isinstance(goals.get("away"), int):
                                score_map[fid] = (goals["home"], goals["away"])

                        if score_map:
                            day_record = {
                                "date": prev_date,
                                "mode": prev.get("mode") or "dual_safe",
                                "safe_won": 0, "safe_total": 0,
                                "value_won": 0, "value_total": 0,
                                "btts_won": 0, "btts_total": 0,
                                "radar_won": 0, "radar_total": 0,
                                "matches": []
                            }
                            # 1) Resmi Saglam Kupon maclari (SAĞLAM 1 & SAĞLAM 2)
                            for p in prev_picks:
                                fid = p.get("fixture_id")
                                if fid not in score_map:
                                    continue
                                hg, ag = score_map[fid]
                                won = evaluate_pick_outcome(p.get("pick_key"), hg, ag)
                                if won is None:
                                    continue
                                grp = p.get("coupon_type") or "safe1"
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
                                    "league": p.get("league") or "",
                                    "pick": p.get("pick"),
                                    "odds": p.get("odds"),
                                    "score": f"{hg}-{ag}",
                                    "coupon": grp,
                                    "is_official": True,
                                    "won": won
                                })

                            # 2) Alternatif 4'lu KG Var Ozel Kuponu (bagimsiz 'btts' sayaci ve etiketiyle)
                            btts_graded_pairs = set()
                            for b in prev_btts:
                                if not isinstance(b, dict):
                                    continue
                                fid = b.get("fixture_id")
                                if fid not in score_map:
                                    continue
                                hg, ag = score_map[fid]
                                won = evaluate_pick_outcome(b.get("pick_key") or "btts_yes", hg, ag)
                                if won is None:
                                    continue
                                day_record["btts_total"] += 1
                                if won:
                                    day_record["btts_won"] += 1
                                btts_graded_pairs.add((fid, b.get("pick_key") or "btts_yes"))
                                day_record["matches"].append({
                                    "match": f"{b.get('home')} - {b.get('away')}",
                                    "league": b.get("league") or "",
                                    "pick": b.get("pick") or "KG Var",
                                    "odds": b.get("odds"),
                                    "score": f"{hg}-{ag}",
                                    "coupon": "btts",
                                    "is_official": False,
                                    "won": won
                                })

                            # 3) Kupon disi Lig & Avrupa Radari maclari (ayri 'radar' etiketi ve sayaciyla)
                            for r in prev_extra_radar:
                                fid = r.get("fixture_id")
                                if fid not in score_map:
                                    continue
                                if (fid, r.get("pick_key")) in btts_graded_pairs:
                                    continue
                                hg, ag = score_map[fid]
                                won = evaluate_pick_outcome(r.get("pick_key"), hg, ag)
                                if won is None:
                                    continue
                                day_record["radar_total"] += 1
                                if won:
                                    day_record["radar_won"] += 1
                                day_record["matches"].append({
                                    "match": f"{r.get('home')} - {r.get('away')}",
                                    "league": r.get("league") or "",
                                    "pick": r.get("pick"),
                                    "odds": r.get("odds"),
                                    "score": f"{hg}-{ag}",
                                    "coupon": "radar",
                                    "is_official": False,
                                    "filter_reason": r.get("filter_reason") or "",
                                    "won": won
                                })

                            if (day_record["safe_total"] + day_record["value_total"] + day_record["btts_total"] + day_record["radar_total"]) > 0:
                                history.append(day_record)
                                history = history[-14:]
                                os.makedirs(os.path.dirname(karne_path), exist_ok=True)
                                with open(karne_path, "w", encoding="utf-8") as f:
                                    json.dump(history, f, ensure_ascii=False, indent=2)
                                print(
                                    f"[KARNE] {prev_date} sonuclari islendi: "
                                    f"S1 {day_record['safe_won']}/{day_record['safe_total']} | "
                                    f"S2 {day_record['value_won']}/{day_record['value_total']} | "
                                    f"KG4 {day_record['btts_won']}/{day_record['btts_total']} | "
                                    f"Radar {day_record['radar_won']}/{day_record['radar_total']}"
                                )
                        else:
                            print(f"[KARNE] {prev_date} icin bitmis skor eslesmedi (maclar henuz sonuclanmamis olabilir).")
        except Exception as e:
            print(f"[BILGI] Karne guncelleme atlandi: {e}")

    if not history:
        return None, [], prefetched_by_date

    recent7 = history[-7:]
    sw = sum(d.get("safe_won", 0) for d in recent7)
    st = sum(d.get("safe_total", 0) for d in recent7)
    vw = sum(d.get("value_won", 0) for d in recent7)
    vt = sum(d.get("value_total", 0) for d in recent7)
    bw = sum(d.get("btts_won", 0) for d in recent7)
    bt = sum(d.get("btts_total", 0) for d in recent7)
    rw = sum(d.get("radar_won", 0) for d in recent7)
    rt = sum(d.get("radar_total", 0) for d in recent7)
    last_day = recent7[-1]

    summary = {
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
        "btts_won": bw,
        "btts_total": bt,
        "radar_won": rw,
        "radar_total": rt,
        "last_date": last_day.get("date"),
        "last_safe1": f"{last_day.get('safe_won', 0)}/{last_day.get('safe_total', 0)}",
        "last_safe2": f"{last_day.get('value_won', 0)}/{last_day.get('value_total', 0)}",
        "last_btts": f"{last_day.get('btts_won', 0)}/{last_day.get('btts_total', 0)}",
        "last_radar": f"{last_day.get('radar_won', 0)}/{last_day.get('radar_total', 0)}",
    }
    return summary, history, prefetched_by_date


def is_convenient_kickoff(fx):
    """Turkiye saatiyle 09:00 - 23:15 arasi baslayan maclari True dondurur (gece yarisi/sabaha karsi maclari eler)."""
    iso = (fx.get("fixture") or {}).get("date") or ""
    if not iso:
        return True
    try:
        dt = datetime.fromisoformat(iso.replace("Z", "+00:00")).astimezone(TR_TZ)
        if dt.hour < MIN_KICKOFF_HOUR_TR:
            return False
        if dt.hour > MAX_KICKOFF_HOUR_TR or (dt.hour == MAX_KICKOFF_HOUR_TR and dt.minute > MAX_KICKOFF_MIN_TR):
            return False
        return True
    except Exception:
        return True


def select_diverse_candidates(upcoming, today_iso, max_total=DEFAULT_MAX_CANDIDATES, max_per_league=MAX_PER_LEAGUE_SCAN, legal_bulten=None):
    """
    3 kademeli bolge ve saat onceligi:
      1) Turkiye & Avrupa 1. Ligleri + UEFA (09:00 - 23:15 TR)
      2) Avrupa 2. Ligleri & Ulusal Kupalar (09:00 - 23:15 TR) -> sadece 1. kademe < 14 macsa
      3) Acil Yedek: Amerika/APAC veya 23:15 sonrasi -> YALNIZCA ilk 2 kademe toplam < 8 macsa!
    """
    def _pick_from_pool(fixtures_src, league_dict, limit_n, exclude_ids):
        by_league = defaultdict(list)
        for fx in fixtures_src:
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
                if 13 <= dt.hour <= 22:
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

    convenient = [f for f in upcoming if is_convenient_kickoff(f)]
    used_ids = set()

    # Kademe 0a (UEFA ONCELIGI): Sampiyonlar Ligi, Avrupa Ligi ve Konferans Ligi maclarinin TAMAMI once alinir!
    uefa_pool = {lid: RADAR_FEATURED_LEAGUES[lid] for lid in UEFA_COMPETITIONS if lid in RADAR_FEATURED_LEAGUES}
    selected = []
    if uefa_pool:
        uefa_matches = [
            fx for fx in convenient
            if (fx.get("league") or {}).get("id") in uefa_pool
            and (fx.get("fixture") or {}).get("id")
        ]
        uefa_matches.sort(
            key=lambda fx: (
                -uefa_pool.get((fx.get("league") or {}).get("id"), 0),
                (fx.get("fixture") or {}).get("timestamp") or 0,
                (fx.get("fixture") or {}).get("id") or 0,
            )
        )
        for fx in uefa_matches:
            if len(selected) >= max_total:
                break
            fid = (fx.get("fixture") or {}).get("id")
            if fid and fid not in used_ids:
                selected.append(fx)
                used_ids.add(fid)

    def _round_robin_fill(pool_dict, cap_n):
        if not pool_dict or cap_n <= 0 or len(selected) >= max_total:
            return
        by_lg_r = defaultdict(list)
        for fx in convenient:
            fid = (fx.get("fixture") or {}).get("id")
            lid = (fx.get("league") or {}).get("id")
            if fid and fid not in used_ids and lid in pool_dict:
                by_lg_r[lid].append(fx)
        for lid in by_lg_r:
            by_lg_r[lid].sort(key=lambda fx: ((fx.get("fixture") or {}).get("timestamp") or 0, (fx.get("fixture") or {}).get("id") or 0))
        sorted_r_lids = sorted(by_lg_r.keys(), key=lambda lid: pool_dict[lid], reverse=True)
        added = 0
        max_len_r = max((len(v) for v in by_lg_r.values()), default=0)
        for r_idx in range(max_len_r):
            for lid in sorted_r_lids:
                if added >= cap_n or len(selected) >= max_total:
                    break
                if r_idx < len(by_lg_r[lid]):
                    fx = by_lg_r[lid][r_idx]
                    fid = (fx.get("fixture") or {}).get("id")
                    if fid and fid not in used_ids:
                        selected.append(fx)
                        used_ids.add(fid)
                        added += 1
            if added >= cap_n or len(selected) >= max_total:
                break

    # Kademe 0b (1. LIG RADAR ONCELIGI): TR Super Lig, 5 Buyuk Lig, Eredivisie, Portekiz & Buyuk Kupalar
    # Diger Avrupa 1. ligleri (Belcika, Iskocya, Avusturya, Isvicre, Yunanistan vb.) + 2. Lig Radari icin sabit pay ayrilir
    tier1_radar_pool = {
        lid: w for lid, w in RADAR_FEATURED_LEAGUES.items()
        if lid not in UEFA_COMPETITIONS and lid not in RADAR_TIER2_FEATURED
    }
    rem_after_uefa = max(0, max_total - len(selected))
    reserve_other_eu_t1 = max(8, int(rem_after_uefa * 0.26)) if rem_after_uefa >= 20 else (4 if rem_after_uefa >= 12 else 0)
    reserve_radar_t2 = max(10, int(rem_after_uefa * 0.24)) if rem_after_uefa >= 20 else (4 if rem_after_uefa >= 12 else 0)
    t1_radar_cap = max(0, rem_after_uefa - reserve_other_eu_t1 - reserve_radar_t2)
    _round_robin_fill(tier1_radar_pool, t1_radar_cap)

    # Kademe 1a (DIGER AVRUPA 1. LIGLERI): Belcika, Iskocya, Avusturya, Isvicre, Yunanistan, Danimarka, Polonya, Hirvatistan...
    # Saglam kupon adaylari ve Avrupa Adaylari Radari icin her zaman garantili pay alir
    non_radar_tier1 = {lid: w for lid, w in TR_EU_TIER1_LEAGUES.items() if lid not in RADAR_FEATURED_LEAGUES}
    if non_radar_tier1 and len(selected) < max_total:
        eu_t1_cap = min(max_total - len(selected), max(reserve_other_eu_t1, 12))
        selected.extend(_pick_from_pool(convenient, non_radar_tier1, eu_t1_cap, used_ids))

    # Kademe 1b (2. LIG RADARI): Turkiye 1. Lig, Championship, 2. Bundesliga, Serie B, La Liga 2 (dengeli round-robin)
    tier2_radar_pool = {lid: RADAR_FEATURED_LEAGUES[lid] for lid in RADAR_TIER2_FEATURED if lid in RADAR_FEATURED_LEAGUES}
    if tier2_radar_pool and len(selected) < max_total:
        t2_radar_cap = min(max_total - len(selected), max(reserve_radar_t2, 16))
        _round_robin_fill(tier2_radar_pool, t2_radar_cap)

    # Kademe 1c: Hala bos tarama hakki varsa 1. Lig Radar + diger 1. lig + 2. Lig Radar kalanlarini tamamla
    if len(selected) < max_total:
        _round_robin_fill(tier1_radar_pool, max_total - len(selected))
    if len(selected) < max_total:
        selected.extend(_pick_from_pool(convenient, TR_EU_TIER1_LEAGUES, max_total - len(selected), used_ids))
    if len(selected) < max_total:
        _round_robin_fill(tier2_radar_pool, max_total - len(selected))

    # Kademe 2: Turkiye 1. Lig, Avrupa 2. Ligleri & Avrupa Yerel Kupalari (tum kalan tarama hakki boyunca dahil!)
    if len(selected) < max_total:
        tier2_dynamic = dict(TR_EU_TIER2_LEAGUES)
        for fx in convenient:
            lid = (fx.get("league") or {}).get("id")
            if lid and lid not in TR_EU_TIER1_LEAGUES and lid not in tier2_dynamic and is_european_domestic_cup(fx):
                tier2_dynamic[lid] = 77
        extra_eu = _pick_from_pool(convenient, tier2_dynamic, max_total - len(selected), used_ids)
        selected.extend(extra_eu)

    # Kademe 3 (DAR GUN & TATIL YEDEGI): Sadece o gun TR + Avrupa 1./2. liglerde < 22 uygun mac varsa devreye girer!
    # Normal hafta sonlarinda hic calismaz; Pazartesi / tatil gunlerinde Radarda en az 15+ mac olmasini garanti eder.
    used_emergency = False
    sparse_target = min(24, max_total)
    if len(selected) < min(22, max_total):
        used_emergency = True
        # 3a) Oncelik: Dar gun yedek profesyonel ligler (National League, Misir, Israil, Fas, Katar, BAE, K. Irlanda...)
        extra_backup = _pick_from_pool(convenient, LOW_DAY_BACKUP_LEAGUES, sparse_target - len(selected), used_ids)
        selected.extend(extra_backup)

        # 3b) Hala hedef altindaysa 23:45 sonrasi TR/Avrupa ve Amerika/APAC yedek ligleri
        if len(selected) < sparse_target:
            all_eu = dict(TR_EU_TIER1_LEAGUES)
            all_eu.update(TR_EU_TIER2_LEAGUES)
            extra_late_eu = _pick_from_pool(upcoming, all_eu, sparse_target - len(selected), used_ids)
            selected.extend(extra_late_eu)
        if len(selected) < sparse_target:
            extra_americas = _pick_from_pool(upcoming, AMERICAS_APAC_EMERGENCY_LEAGUES, sparse_target - len(selected), used_ids)
            selected.extend(extra_americas)

        # 3c) Hala < 22 macsa ve canli Iddaa/Nesine bulteni varsa, bultende aktif 1-X-2 orani acik tum erkek pro maclari ekle!
        if len(selected) < sparse_target and legal_bulten:
            iddaa_extras = []
            for fx in convenient + [u for u in upcoming if not is_convenient_kickoff(u)]:
                fid = (fx.get("fixture") or {}).get("id")
                if not fid or fid in used_ids:
                    continue
                if not is_playable_men_pro_fixture(fx):
                    continue
                tm_e = fx.get("teams") or {}
                h_e = (tm_e.get("home") or {}).get("name", "")
                a_e = (tm_e.get("away") or {}).get("name", "")
                k_ts_e = (fx.get("fixture") or {}).get("timestamp") or 0
                m_od_e = lookup_legal_odds_for_match(h_e, a_e, k_ts_e, legal_bulten)
                if m_od_e and all(k in m_od_e for k in ("ms1", "msx", "ms2")):
                    iddaa_extras.append((0 if is_convenient_kickoff(fx) else 1, -len(m_od_e), k_ts_e, fx))
            iddaa_extras.sort(key=lambda x: (x[0], x[1], x[2]))
            for _, _, _, fx in iddaa_extras:
                if len(selected) >= sparse_target:
                    break
                fid = (fx.get("fixture") or {}).get("id")
                if fid and fid not in used_ids:
                    selected.append(fx)
                    used_ids.add(fid)

    return selected, used_emergency


def poisson_pmf(lam, k):
    if lam <= 0:
        return 1.0 if k == 0 else 0.0
    return (math.exp(-lam) * (lam ** k)) / math.factorial(k)


def compute_poisson_markets(lam_home, lam_away, max_goals=6):
    lam_h = max(0.25, min(3.8, lam_home))
    lam_a = max(0.20, min(3.6, lam_away))

    p_home = p_draw = p_away = p_over15 = p_over25 = p_under35 = p_under45 = p_btts = 0.0
    p_home_o15 = p_away_o15 = p_ms1_o15 = p_ms2_o15 = p_ms1_o25 = p_ms2_o25 = 0.0
    p_ms1_u35 = p_ms2_u35 = p_ms1_u45 = p_ms2_u45 = 0.0
    for hg in range(max_goals + 1):
        ph = poisson_pmf(lam_h, hg)
        for ag in range(max_goals + 1):
            pa = poisson_pmf(lam_a, ag)
            p = ph * pa
            tot_g = hg + ag
            if hg > ag:
                p_home += p
                if tot_g >= 2:
                    p_ms1_o15 += p
                if tot_g >= 3:
                    p_ms1_o25 += p
                if tot_g <= 3:
                    p_ms1_u35 += p
                if tot_g <= 4:
                    p_ms1_u45 += p
            elif hg == ag:
                p_draw += p
            else:
                p_away += p
                if tot_g >= 2:
                    p_ms2_o15 += p
                if tot_g >= 3:
                    p_ms2_o25 += p
                if tot_g <= 3:
                    p_ms2_u35 += p
                if tot_g <= 4:
                    p_ms2_u45 += p
            if hg >= 2:
                p_home_o15 += p
            if ag >= 2:
                p_away_o15 += p
            if tot_g >= 2:
                p_over15 += p
            if tot_g >= 3:
                p_over25 += p
            if tot_g <= 3:
                p_under35 += p
            if tot_g <= 4:
                p_under45 += p
            if hg >= 1 and ag >= 1:
                p_btts += p

    total = p_home + p_draw + p_away
    if total > 0:
        p_home /= total
        p_draw /= total
        p_away /= total
        p_home_o15 /= total
        p_away_o15 /= total
        p_ms1_o15 /= total
        p_ms2_o15 /= total
        p_ms1_o25 /= total
        p_ms2_o25 /= total
        p_ms1_u35 /= total
        p_ms2_u35 /= total
        p_ms1_u45 /= total
        p_ms2_u45 /= total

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
        "under45": p_under45,
        "btts_yes": p_btts,
        "btts_no": max(0.0, 1.0 - p_btts),
        "home_over15": p_home_o15,
        "away_over15": p_away_o15,
        "ms1_over15": p_ms1_o15,
        "ms2_over15": p_ms2_o15,
        "ms1_over25": p_ms1_o25,
        "ms2_over25": p_ms2_o25,
        "ms1_under35": p_ms1_u35,
        "ms2_under35": p_ms2_u35,
        "ms1_under45": p_ms1_u45,
        "ms2_under45": p_ms2_u45,
    }




# =============================================================================
# v11.5 DERIN MAC SIMULASYON MOTORU (5.000 Senaryo: Piyasa Cipali + Dixon-Coles + Oyun Durumu)
# =============================================================================
def _build_poisson_cdf(lam, max_k=7):
    lam = max(0.05, min(4.5, lam))
    cdf = []
    acc = 0.0
    p = math.exp(-lam)
    for k in range(max_k + 1):
        if k > 0:
            p *= lam / k
        acc += p
        cdf.append(acc)
    cdf[-1] = 1.0
    return tuple(cdf)


def _sample_cdf(cdf, u):
    for k, c in enumerate(cdf):
        if u <= c:
            return k
    return len(cdf) - 1


def extract_market_implied_lambdas(market_odds_dict):
    """
    Canli Iddaa/Nesine 1-X-2 (+ varsa 2.5 Alt/Ust veya 3.5 Alt) oranlarindan
    piyasanin fiyatladigi (lam_home_mkt, lam_away_mkt) guc dengesini cikarir.
    Derbi, hava, motivasyon ve kadro bilgisini dogrudan simulasyona cipalar!
    """
    if not market_odds_dict:
        return None, None
    o1 = market_odds_dict.get("ms1")
    ox = market_odds_dict.get("msx")
    o2 = market_odds_dict.get("ms2")
    if not (o1 and ox and o2):
        return None, None
    if o1 < 1.02 or ox < 1.02 or o2 < 1.02:
        return None, None

    i1, ix, i2 = 1.0 / o1, 1.0 / ox, 1.0 / o2
    s_inv = i1 + ix + i2
    if s_inv < 1.02 or s_inv > 1.32:
        return None, None
    t1, t2 = i1 / s_inv, i2 / s_inv
    payout = max(0.84, min(0.92, 1.0 / s_inv))

    lam_tot = None
    if market_odds_dict.get("over25") and market_odds_dict.get("under25"):
        io, iu = 1.0 / market_odds_dict["over25"], 1.0 / market_odds_dict["under25"]
        p_o25 = max(0.08, min(0.92, io / (io + iu)))
        lam_tot = _solve_lambda_from_prob(p_o25, is_over=True, k_line=3)
    elif market_odds_dict.get("over25"):
        p_o25 = max(0.10, min(0.90, payout / market_odds_dict["over25"]))
        lam_tot = _solve_lambda_from_prob(p_o25, is_over=True, k_line=3)
    elif market_odds_dict.get("under25"):
        p_u25 = max(0.10, min(0.90, payout / market_odds_dict["under25"]))
        lam_tot = _solve_lambda_from_prob(p_u25, is_over=False, k_line=2)
    elif market_odds_dict.get("under35"):
        p_u35 = max(0.20, min(0.94, payout / market_odds_dict["under35"]))
        lam_tot = _solve_lambda_from_prob(p_u35, is_over=False, k_line=3)

    if lam_tot is None:
        lam_tot = 2.55

    target_diff = t1 - t2
    lo_r, hi_r = 0.08, 0.92
    for _ in range(22):
        mid_r = (lo_r + hi_r) / 2.0
        pm_try = compute_poisson_markets(mid_r * lam_tot, (1.0 - mid_r) * lam_tot, max_goals=6)
        if (pm_try["ms1"] - pm_try["ms2"]) < target_diff:
            lo_r = mid_r
        else:
            hi_r = mid_r
    r_best = (lo_r + hi_r) / 2.0
    return max(0.25, min(3.4, r_best * lam_tot)), max(0.20, min(3.2, (1.0 - r_best) * lam_tot))


def compute_calibrated_lambdas(raw_xg_h, raw_xg_a, league_id, is_dom_cup, h_prof, a_prof, market_odds_dict=None, h_inj_cnt=0, a_inj_cnt=0, h_rest_days=None, a_rest_days=None, h_motiv=None, a_motiv=None, h_travel_tired=False, a_travel_tired=False, intel_adj=None):
    """
    v11.5 Ortalamaya Donuslu (Mean-Regressed) + Piyasa Cipali + Sakatlik Indirimli xG Motoru:
    1) 5 maclik sicak serilerin xG'yi 3.70+ sisirmesini engellemek icin lig tabanina %28 geri ceker.
    2) Clean-sheet / failed-to-score profiliyle ince ayar yapar.
    3) Canli Iddaa/Nesine 1-X-2 + Alt/Ust varsa piyasa guc dengesiyle (%50 yerel / %65 UEFA-Kupa) harmanlar.
    4) Kesin eksik/sakat oyuncular varsa o takimin hucum gucunu dogrudan dusurur.
    """
    if league_id in CONTROLLED_UNDER_LEAGUES:
        base_h, base_a = 1.30, 1.00
    elif league_id in HIGH_TEMPO_NO_UNDER_LEAGUES:
        base_h, base_a = 1.56, 1.24
    else:
        base_h, base_a = 1.42, 1.12

    stat_h = (0.72 * raw_xg_h) + (0.28 * base_h)
    stat_a = (0.72 * raw_xg_a) + (0.28 * base_a)

    h_cs = h_prof.get("cs_rate") if h_prof else None
    a_cs = a_prof.get("cs_rate") if a_prof else None
    h_fts = h_prof.get("fts_rate") if h_prof else None
    a_fts = a_prof.get("fts_rate") if a_prof else None

    if a_cs is not None and a_cs >= 0.40:
        stat_h *= 0.94
    elif a_cs is not None and a_cs <= 0.12:
        stat_h *= 1.04
    if h_fts is not None and h_fts >= 0.35:
        stat_h *= 0.94

    if h_cs is not None and h_cs >= 0.40:
        stat_a *= 0.94
    elif h_cs is not None and h_cs <= 0.12:
        stat_a *= 1.04
    if a_fts is not None and a_fts >= 0.35:
        stat_a *= 0.94

    mkt_h, mkt_a = extract_market_implied_lambdas(market_odds_dict)
    if mkt_h is not None and mkt_a is not None:
        is_uefa_cup = (league_id in UEFA_COMPETITIONS) or (league_id in MAJOR_DOMESTIC_CUPS) or bool(is_dom_cup)
        # v11.5: Piyasayi koru korune kopyalamamak icin dengeli cipa (%35 yerel / %50 UEFA-Kupa)
        w_mkt = 0.50 if is_uefa_cup else 0.35
        lam_h = (w_mkt * mkt_h) + ((1.0 - w_mkt) * stat_h)
        lam_a = (w_mkt * mkt_a) + ((1.0 - w_mkt) * stat_a)
    else:
        lam_h, lam_a = stat_h, stat_a

    # v11.5 YORGUNLUK + SEYAHAT (72 SAAT SIKISMASI) xG DENGESI:
    h_tired = (h_rest_days is not None and h_rest_days <= 3)
    a_tired = (a_rest_days is not None and a_rest_days <= 3)
    if h_tired and a_tired:
        lam_h *= 0.92
        lam_a *= 0.92
    elif h_tired:
        lam_h *= (0.89 if h_travel_tired else 0.91)
        lam_a *= 1.03
    elif a_tired:
        lam_a *= (0.89 if a_travel_tired else 0.91)
        lam_h *= 1.03

    # v11.5 PUAN DURUMU / HEDEF BASKISI xG AYARI:
    if a_motiv == "relegation_fight" and h_motiv in ("title_race", "euro_playoff"):
        lam_a *= 0.90
        lam_h *= 0.97
    elif h_motiv == "relegation_fight" and a_motiv in ("title_race", "euro_playoff"):
        lam_h *= 0.94
    elif h_motiv == "midtable_safe" and a_motiv == "midtable_safe":
        lam_h *= 0.96
        lam_a *= 0.96

    # Aktif sakatlik / eksik kadro xG indirimi
    if h_inj_cnt >= 7:
        lam_h *= 0.84
        lam_a *= 1.05
    elif h_inj_cnt >= 5:
        lam_h *= 0.90
        lam_a *= 1.03
    elif h_inj_cnt >= 3:
        lam_h *= 0.95
        lam_a *= 1.01

    if a_inj_cnt >= 7:
        lam_a *= 0.84
        lam_h *= 1.05
    elif a_inj_cnt >= 5:
        lam_a *= 0.90
        lam_h *= 1.03
    elif a_inj_cnt >= 3:
        lam_a *= 0.95
        lam_h *= 1.01

    # v11.5 SIMULASYON ONCESI ISTIHBARAT KATSAYISI (Taktik + Hoca + Rol Bazli Eksik + Hava):
    if isinstance(intel_adj, dict):
        h_adj = max(-0.16, min(0.10, safe_float(intel_adj.get("home_xg_adj"), 0.0)))
        a_adj = max(-0.16, min(0.10, safe_float(intel_adj.get("away_xg_adj"), 0.0)))
        t_adj = max(-0.12, min(0.10, safe_float(intel_adj.get("tempo_adj"), 0.0)))
        lam_h *= (1.0 + h_adj) * (1.0 + t_adj)
        lam_a *= (1.0 + a_adj) * (1.0 + t_adj)

    return max(0.24, min(3.40, lam_h)), max(0.20, min(3.20, lam_a))


def scoreline_wins_pick(pick_key, hg, ag):
    tot = hg + ag
    if pick_key == "ms1": return hg > ag
    if pick_key == "msx": return hg == ag
    if pick_key == "ms2": return ag > hg
    if pick_key == "dc1x": return hg >= ag
    if pick_key == "dc12": return hg != ag
    if pick_key == "dcx2": return ag >= hg
    if pick_key == "btts_yes": return hg >= 1 and ag >= 1
    if pick_key == "btts_no": return hg == 0 or ag == 0
    if pick_key == "over15": return tot >= 2
    if pick_key == "over25": return tot >= 3
    if pick_key == "under25": return tot <= 2
    if pick_key == "under35": return tot <= 3
    if pick_key == "home_over15": return hg >= 2
    if pick_key == "away_over15": return ag >= 2
    if pick_key == "ms1_over15": return hg > ag and tot >= 2
    if pick_key == "ms2_over15": return ag > hg and tot >= 2
    if pick_key == "ms1_over25": return hg > ag and tot >= 3
    if pick_key == "ms2_over25": return ag > hg and tot >= 3
    if pick_key == "ms1_under35": return hg > ag and tot <= 3
    if pick_key == "ms2_under35": return ag > hg and tot <= 3
    if pick_key == "ms1_under45": return hg > ag and tot <= 4
    if pick_key == "ms2_under45": return ag > hg and tot <= 4
    return False


def compute_modal_support(pick_key, top5_scores):
    """
    Simulasyonda en sik tekrar eden ilk 5 (ve ilk 3) kesin skorun kac tanesinin
    secilen bahsi kazandirdigini hesaplar.
    """
    if not top5_scores:
        return 0, 0.0, 0
    hits5 = 0
    hits3 = 0
    mass = 0.0
    for idx, ((hg, ag), p) in enumerate(top5_scores):
        if scoreline_wins_pick(pick_key, hg, ag):
            hits5 += 1
            mass += p
            if idx < 3:
                hits3 += 1
    return hits5, round(mass * 100.0, 1), hits3


def simulate_match_monte_carlo(lam_h, lam_a, seed=42, league_id=None, h_cs=None, a_cs=None, n_sims=SIM_RUNS):
    """
    v11.5 Iki Yarili Oyun-Durumu + Tempo Dagilimli + Dixon-Coles Monte Carlo Mac Simulatoru:
    - Her maci deterministik olarak 5.000 kez oynatir (1. yari -> devre skoru tepkisi -> 2. yari).
    - 0-0 kilitlenme, 1-0 skor koruma, 2+ farkta tempo dusurme ve acik tempo rejimlerini modeller.
    - En cok tekrar eden ilk 5 skoru (modal senaryolar) ve her marketin gerceklesme yuzdesini doner.
    """
    rng = random.Random(int(seed) & 0xFFFFFFFF)
    lam_h = max(0.22, min(3.40, lam_h))
    lam_a = max(0.18, min(3.20, lam_a))

    is_controlled = league_id in CONTROLLED_UNDER_LEAGUES
    is_high_tempo = league_id in HIGH_TEMPO_NO_UNDER_LEAGUES

    if is_controlled:
        tempo_grid = ((0.76, 0.22), (0.90, 0.28), (1.00, 0.28), (1.10, 0.14), (1.22, 0.08))
        dc_rho = -0.09
    elif is_high_tempo:
        tempo_grid = ((0.80, 0.14), (0.92, 0.22), (1.02, 0.28), (1.14, 0.22), (1.28, 0.14))
        dc_rho = -0.05
    else:
        tempo_grid = ((0.78, 0.18), (0.90, 0.24), (1.00, 0.28), (1.11, 0.18), (1.24, 0.12))
        dc_rho = -0.07

    solid_def = ((h_cs is not None and h_cs >= 0.28) or (a_cs is not None and a_cs >= 0.28)) or is_controlled
    stalemate_mult = 0.91 if solid_def else 0.97
    lead_def_mult = 0.91 if is_controlled else 0.95

    reg_cdf = []
    acc_w = 0.0
    reg_h1 = []
    reg_a1 = []
    reg_h2 = []
    reg_a2 = []
    for mult, w in tempo_grid:
        acc_w += w
        reg_cdf.append(acc_w)
        lh_m = lam_h * mult
        la_m = lam_a * mult
        reg_h1.append(_build_poisson_cdf(0.43 * lh_m, 5))
        reg_a1.append(_build_poisson_cdf(0.43 * la_m, 5))
        h2_b = 0.57 * lh_m
        a2_b = 0.57 * la_m
        reg_h2.append((
            _build_poisson_cdf(h2_b * stalemate_mult, 6),  # 0: 0-0
            _build_poisson_cdf(h2_b * lead_def_mult, 6),   # 1: ev +1
            _build_poisson_cdf(h2_b * 1.07, 6),            # 2: dep +1
            _build_poisson_cdf(h2_b * 0.85, 6),            # 3: ev +2+
            _build_poisson_cdf(h2_b * 0.96, 6),            # 4: dep +2+
            _build_poisson_cdf(h2_b * 1.04, 6),            # 5: gollu beraberlik
        ))
        reg_a2.append((
            _build_poisson_cdf(a2_b * stalemate_mult, 6),
            _build_poisson_cdf(a2_b * 1.07, 6),
            _build_poisson_cdf(a2_b * lead_def_mult, 6),
            _build_poisson_cdf(a2_b * 0.96, 6),
            _build_poisson_cdf(a2_b * 0.85, 6),
            _build_poisson_cdf(a2_b * 1.04, 6),
        ))
    reg_cdf[-1] = 1.0
    reg_cdf = tuple(reg_cdf)

    score_counts = defaultdict(int)
    ht_win_h = 0
    ht_win_a = 0
    rnd = rng.random

    for _ in range(n_sims):
        u_r = rnd()
        r_idx = 0
        while r_idx < 4 and u_r > reg_cdf[r_idx]:
            r_idx += 1

        h1 = _sample_cdf(reg_h1[r_idx], rnd())
        a1 = _sample_cdf(reg_a1[r_idx], rnd())

        if h1 == 0 and a1 == 0:
            st = 0
        elif h1 == a1:
            st = 5
        elif h1 == a1 + 1:
            st = 1
        elif a1 == h1 + 1:
            st = 2
        elif h1 >= a1 + 2:
            st = 3
        else:
            st = 4

        h2 = _sample_cdf(reg_h2[r_idx][st], rnd())
        a2 = _sample_cdf(reg_a2[r_idx][st], rnd())

        hg = h1 + h2
        ag = a1 + a2
        score_counts[(hg, ag)] += 1
        if (h1 > a1) or (h2 > a2):
            ht_win_h += 1
        if (a1 > h1) or (a2 > h2):
            ht_win_a += 1

    # Hafif Dixon-Coles dusuk skor korelasyonu (0-0, 1-0, 0-1, 1-1)
    probs_grid = {k: v / n_sims for k, v in score_counts.items()}
    for (hg, ag), p in list(probs_grid.items()):
        if hg == 0 and ag == 0:
            tau = max(0.86, min(1.16, 1.0 - lam_h * lam_a * dc_rho))
            probs_grid[(hg, ag)] = p * tau
        elif hg == 0 and ag == 1:
            tau = max(0.86, min(1.16, 1.0 + lam_h * dc_rho))
            probs_grid[(hg, ag)] = p * tau
        elif hg == 1 and ag == 0:
            tau = max(0.86, min(1.16, 1.0 + lam_a * dc_rho))
            probs_grid[(hg, ag)] = p * tau
        elif hg == 1 and ag == 1:
            tau = max(0.86, min(1.16, 1.0 - dc_rho))
            probs_grid[(hg, ag)] = p * tau

    norm_s = sum(probs_grid.values()) or 1.0
    for k in probs_grid:
        probs_grid[k] /= norm_s

    top5_scores = sorted(probs_grid.items(), key=lambda x: x[1], reverse=True)[:5]

    mk = {
        "ms1": 0.0, "msx": 0.0, "ms2": 0.0,
        "over15": 0.0, "over25": 0.0, "under25": 0.0, "under35": 0.0, "under45": 0.0,
        "btts_yes": 0.0, "home_over15": 0.0, "away_over15": 0.0,
        "ms1_over15": 0.0, "ms2_over15": 0.0, "ms1_over25": 0.0, "ms2_over25": 0.0,
        "ms1_under35": 0.0, "ms2_under35": 0.0, "ms1_under45": 0.0, "ms2_under45": 0.0,
    }
    for (hg, ag), p in probs_grid.items():
        tot = hg + ag
        if hg > ag:
            mk["ms1"] += p
            if tot >= 2: mk["ms1_over15"] += p
            if tot >= 3: mk["ms1_over25"] += p
            if tot <= 3: mk["ms1_under35"] += p
            if tot <= 4: mk["ms1_under45"] += p
        elif hg == ag:
            mk["msx"] += p
        else:
            mk["ms2"] += p
            if tot >= 2: mk["ms2_over15"] += p
            if tot >= 3: mk["ms2_over25"] += p
            if tot <= 3: mk["ms2_under35"] += p
            if tot <= 4: mk["ms2_under45"] += p
        if tot >= 2: mk["over15"] += p
        if tot >= 3: mk["over25"] += p
        if tot <= 2: mk["under25"] += p
        if tot <= 3: mk["under35"] += p
        if tot <= 4: mk["under45"] += p
        if hg >= 1 and ag >= 1: mk["btts_yes"] += p
        if hg >= 2: mk["home_over15"] += p
        if ag >= 2: mk["away_over15"] += p

    mk["dc1x"] = mk["ms1"] + mk["msx"]
    mk["dcx2"] = mk["ms2"] + mk["msx"]
    mk["btts_no"] = max(0.0, 1.0 - mk["btts_yes"])
    mk["home_win_half"] = ht_win_h / n_sims
    mk["away_win_half"] = ht_win_a / n_sims
    return mk, top5_scores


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


def _parse_score_total(score_str):
    """'4-1' gibi skor dizisinden toplam gol sayisini (5) cikarir."""
    if not score_str or "-" not in str(score_str):
        return 0
    parts = str(score_str).split("-")
    if len(parts) != 2:
        return 0
    return safe_int(parts[0], 0) + safe_int(parts[1], 0)


def extract_team_profile(league_obj, side):
    """
    /predictions icinden ekstra 0 krediyle gelen saha hakimiyeti, clean_sheet,
    failed_to_score ve patlama (biggest win/loss) verilerini cikarir.
    """
    fx = league_obj.get("fixtures") or {}
    played_side = safe_int((fx.get("played") or {}).get(side), 0)
    played_total = safe_int((fx.get("played") or {}).get("total"), 0)

    # Ev/deplasman ornegi en az 3 macsa o sahayi, degilse genel toplami kullan
    use_key = side if played_side >= 3 else "total"
    played = played_side if played_side >= 3 else played_total

    wins = safe_int((fx.get("wins") or {}).get(use_key), 0)
    draws = safe_int((fx.get("draws") or {}).get(use_key), 0)
    loses = safe_int((fx.get("loses") or {}).get(use_key), 0)

    cs_raw = safe_int((league_obj.get("clean_sheet") or {}).get(use_key), -1)
    fts_raw = safe_int((league_obj.get("failed_to_score") or {}).get(use_key), -1)

    biggest = league_obj.get("biggest") or {}
    bw = biggest.get("wins") or {}
    bl = biggest.get("loses") or {}
    max_match_goals = max(
        _parse_score_total(bw.get("home")),
        _parse_score_total(bw.get("away")),
        _parse_score_total(bl.get("home")),
        _parse_score_total(bl.get("away")),
    )

    if played > 0:
        unbeaten_rate = (wins + draws) / played
        win_rate = wins / played
        loss_rate = loses / played
        cs_rate = (cs_raw / played) if cs_raw >= 0 else None
        fts_rate = (fts_raw / played) if fts_raw >= 0 else None
    else:
        unbeaten_rate = win_rate = loss_rate = None
        cs_rate = fts_rate = None

    return {
        "played": played,
        "played_side": played_side,
        "unbeaten_rate": unbeaten_rate,
        "win_rate": win_rate,
        "loss_rate": loss_rate,
        "cs_rate": cs_rate,
        "fts_rate": fts_rate,
        "max_match_goals": max_match_goals,
    }


def evaluate_fixture_safe_angles(fixture, pred_payload, congested_map=None, market_odds_dict=None, rest_map=None, standings_map=None, pre_intel=None, inj_counts=(0, 0)):
    """
    Tek bir mac icin:
    - Clean sheet & failed_to_score
    - Ev/deplasman kaybetmeme & yenilme hakimiyeti
    - 3.5 Alt patlama/lig korumasi
    - Avrupa/Kupa fikstur yogunlugu rotasyon korumasi
    kullanarak YALNIZCA yuksek guvenli SAGLAM acilari uretir.
    """
    congested_map = congested_map or {}
    fx = fixture.get("fixture", {})
    lg = fixture.get("league", {})
    tm = fixture.get("teams", {})

    home_id = (tm.get("home") or {}).get("id")
    away_id = (tm.get("away") or {}).get("id")
    home_name = (tm.get("home") or {}).get("name", "Ev Sahibi")
    away_name = (tm.get("away") or {}).get("name", "Deplasman")
    league_id = lg.get("id")
    league_name = lg.get("name", "Lig")
    country = lg.get("country", "")
    is_tier1 = league_id in TR_EU_TIER1_LEAGUES
    is_backup_league = (league_id not in TR_EU_TIER1_LEAGUES) and (league_id not in TR_EU_TIER2_LEAGUES) and (not is_european_domestic_cup(fixture))
    is_unvetted_league = (league_id not in KNOWN_COUPON_LEAGUES) and (league_id not in NO_COUPON_LOWER_LEAGUES) and (not is_european_domestic_cup(fixture))
    is_major_cup = league_id in MAJOR_DOMESTIC_CUPS
    is_dom_cup = is_major_cup or is_european_domestic_cup(fixture)
    is_league_match = (league_id not in UEFA_AND_CUP_LEAGUES) and (not is_dom_cup)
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

    home_cong_note = congested_map.get(home_id) if is_league_match else None
    away_cong_note = congested_map.get(away_id) if is_league_match else None

    rest_map = rest_map or {}
    standings_map = standings_map or {}
    h_rest_entry = rest_map.get(home_id)
    a_rest_entry = rest_map.get(away_id)
    h_rest_days = _rest_days_val(h_rest_entry)
    a_rest_days = _rest_days_val(a_rest_entry)
    h_travel_tired = _rest_is_away_trip(h_rest_entry)
    a_travel_tired = _rest_is_away_trip(a_rest_entry)
    h_st = standings_map.get((league_id, home_id)) or {}
    a_st = standings_map.get((league_id, away_id)) or {}
    h_motiv = h_st.get("motivation")
    a_motiv = a_st.get("motivation")
    standings_note = (
        f"Ev {h_st['label']} vs Dep {a_st['label']}"
        if (h_st.get("label") and a_st.get("label")) else None
    )
    rest_note = _format_rest_note(h_rest_entry, a_rest_entry)

    teams_data = pred_payload.get("teams", {})
    h_data = teams_data.get("home", {})
    a_data = teams_data.get("away", {})
    preds = pred_payload.get("predictions", {})
    h2h_list = pred_payload.get("h2h", []) or []

    h_league = h_data.get("league", {}) or {}
    a_league = a_data.get("league", {}) or {}

    h_l5 = h_data.get("last_5", {}) or {}
    a_l5 = a_data.get("last_5", {}) or {}
    h_l5_gf_raw = ((h_l5.get("goals") or {}).get("for") or {}).get("average")
    a_l5_gf_raw = ((a_l5.get("goals") or {}).get("for") or {}).get("average")

    h_gf_raw = ((h_league.get("goals") or {}).get("for") or {}).get("average", {}).get("home")
    a_gf_raw = ((a_league.get("goals") or {}).get("for") or {}).get("average", {}).get("away")
    h_gf_tot_raw = ((h_league.get("goals") or {}).get("for") or {}).get("average", {}).get("total")
    a_gf_tot_raw = ((a_league.get("goals") or {}).get("for") or {}).get("average", {}).get("total")

    if h_gf_raw is None and a_gf_raw is None and h_l5_gf_raw is None and a_l5_gf_raw is None:
        return None

    # Bedava gelen zengin profil (clean_sheet, failed_to_score, ev/dep hakimiyeti, patlama)
    h_prof = extract_team_profile(h_league, "home")
    a_prof = extract_team_profile(a_league, "away")

    # Kupa maclarinda veya 0-1 maclik orneklemde son 5 mac (tum kulvarlar) ortalamasina yaslan
    h_use_l5_fb = (h_prof["played_side"] < 2)
    a_use_l5_fb = (a_prof["played_side"] < 2)

    h_l5_gf = safe_float(h_l5_gf_raw, safe_float(h_gf_raw if h_gf_raw is not None else h_gf_tot_raw, 1.35))
    h_l5_ga = safe_float(((h_l5.get("goals") or {}).get("against") or {}).get("average"), safe_float(((h_league.get("goals") or {}).get("against") or {}).get("average", {}).get("home"), 1.15))
    a_l5_gf = safe_float(a_l5_gf_raw, safe_float(a_gf_raw if a_gf_raw is not None else a_gf_tot_raw, 1.15))
    a_l5_ga = safe_float(((a_l5.get("goals") or {}).get("against") or {}).get("average"), safe_float(((a_league.get("goals") or {}).get("against") or {}).get("average", {}).get("away"), 1.35))

    h_gf_home = h_l5_gf if (h_use_l5_fb or h_gf_raw is None) else safe_float(h_gf_raw, 1.35)
    h_ga_home = h_l5_ga if (h_use_l5_fb or ((h_league.get("goals") or {}).get("against") or {}).get("average", {}).get("home") is None) else safe_float(((h_league.get("goals") or {}).get("against") or {}).get("average", {}).get("home"), 1.15)
    a_gf_away = a_l5_gf if (a_use_l5_fb or a_gf_raw is None) else safe_float(a_gf_raw, 1.15)
    a_ga_away = a_l5_ga if (a_use_l5_fb or ((a_league.get("goals") or {}).get("against") or {}).get("average", {}).get("away") is None) else safe_float(((a_league.get("goals") or {}).get("against") or {}).get("average", {}).get("away"), 1.35)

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
    h_recent_draws = home_form_arr.count("B")
    a_recent_draws = away_form_arr.count("B")

    is_volatile = (not is_dom_cup) and (
        abs(h_l5_gf - h_gf_home) > 1.15
        or abs(a_l5_gf - a_gf_away) > 1.15
        or abs(h_l5_ga - h_ga_home) > 1.15
        or abs(a_l5_ga - a_ga_away) > 1.15
    )

    w_season = 0.25 if (is_dom_cup or h_prof["played"] < 3 or a_prof["played"] < 3) else 0.60
    w_last5 = 1.0 - w_season
    raw_xg_home = (w_season * ((h_gf_home + a_ga_away) / 2.0) + w_last5 * ((h_l5_gf + a_l5_ga) / 2.0)) * 1.06
    raw_xg_away = (w_season * ((a_gf_away + h_ga_home) / 2.0) + w_last5 * ((a_l5_gf + h_l5_ga) / 2.0)) * 0.95

    form_edge = max(-0.07, min(0.07, (h_form_pct - a_form_pct) / 650.0))
    raw_xg_home = max(0.28, raw_xg_home * (1.0 + form_edge))
    raw_xg_away = max(0.24, raw_xg_away * (1.0 - form_edge))

    # v11.5: Ortalamaya donuslu + canli piyasa cipali xG + 5.000 oyun-durumu simulasyonu!
    h_ic_pre, a_ic_pre = (inj_counts if isinstance(inj_counts, (tuple, list)) and len(inj_counts) == 2 else (0, 0))
    xg_home, xg_away = compute_calibrated_lambdas(
        raw_xg_home, raw_xg_away, league_id, is_dom_cup, h_prof, a_prof,
        market_odds_dict=market_odds_dict,
        h_inj_cnt=h_ic_pre, a_inj_cnt=a_ic_pre,
        h_rest_days=h_rest_days, a_rest_days=a_rest_days,
        h_motiv=h_motiv, a_motiv=a_motiv,
        h_travel_tired=h_travel_tired, a_travel_tired=a_travel_tired,
        intel_adj=pre_intel,
    )
    total_xg = xg_home + xg_away

    sim_seed = int(fx.get("id") or 0) * 31 + int(kickoff_ts or 0) % 997
    poiss, top5_scores = simulate_match_monte_carlo(
        xg_home, xg_away, seed=sim_seed, league_id=league_id,
        h_cs=h_prof.get("cs_rate"), a_cs=a_prof.get("cs_rate"), n_sims=SIM_RUNS
    )

    api_p_h = safe_float((preds.get("percent") or {}).get("home"), poiss["ms1"] * 100) / 100.0
    api_p_d = safe_float((preds.get("percent") or {}).get("draw"), poiss["msx"] * 100) / 100.0
    api_p_a = safe_float((preds.get("percent") or {}).get("away"), poiss["ms2"] * 100) / 100.0
    if api_p_h + api_p_d + api_p_a > 0.5:
        w_sim_1x2 = 0.85 if market_odds_dict else 0.75
        blended_h = w_sim_1x2 * poiss["ms1"] + (1.0 - w_sim_1x2) * api_p_h
        blended_d = w_sim_1x2 * poiss["msx"] + (1.0 - w_sim_1x2) * api_p_d
        blended_a = w_sim_1x2 * poiss["ms2"] + (1.0 - w_sim_1x2) * api_p_a
        norm = blended_h + blended_d + blended_a
        raw_h = max(0.05, poiss["ms1"])
        raw_a = max(0.05, poiss["ms2"])
        poiss["ms1"] = blended_h / norm
        poiss["msx"] = blended_d / norm
        poiss["ms2"] = blended_a / norm
        poiss["dc1x"] = poiss["ms1"] + poiss["msx"]
        poiss["dcx2"] = poiss["ms2"] + poiss["msx"]
        # MS & 1.5 Ust olasiligini harmanlanan MS 1/2 ile matematiksel tutarli tut
        poiss["ms1_over15"] = min(poiss["ms1"] * 0.94, poiss["ms1_over15"] * (poiss["ms1"] / raw_h))
        poiss["ms2_over15"] = min(poiss["ms2"] * 0.94, poiss["ms2_over15"] * (poiss["ms2"] / raw_a))
        poiss["ms1_over25"] = min(poiss["ms1"] * 0.85, poiss["over25"] * 0.92, poiss["ms1_over25"] * (poiss["ms1"] / raw_h))
        poiss["ms2_over25"] = min(poiss["ms2"] * 0.85, poiss["over25"] * 0.92, poiss["ms2_over25"] * (poiss["ms2"] / raw_a))
        poiss["ms1_under35"] = min(poiss["ms1"] * 0.92, poiss["under35"] * 0.95, poiss["ms1_under35"] * (poiss["ms1"] / raw_h))
        poiss["ms2_under35"] = min(poiss["ms2"] * 0.92, poiss["under35"] * 0.95, poiss["ms2_under35"] * (poiss["ms2"] / raw_a))
        poiss["ms1_under45"] = min(poiss["ms1"] * 0.97, poiss["under45"] * 0.97, poiss["ms1_under45"] * (poiss["ms1"] / raw_h))
        poiss["ms2_under45"] = min(poiss["ms2"] * 0.97, poiss["under45"] * 0.97, poiss["ms2_under45"] * (poiss["ms2"] / raw_a))

    # H2H analizi (4+ gol patlama ve KG Var gecmisi dahil!)
    h2h_recent = h2h_list[:5]
    h2h_over25 = h2h_under35 = h2h_over35 = h2h_btts = h2h_total_goals = 0
    for m in h2h_recent:
        g = m.get("goals") or {}
        gh, ga = g.get("home"), g.get("away")
        if isinstance(gh, int) and isinstance(ga, int):
            h2h_total_goals += (gh + ga)
            if gh + ga >= 3:
                h2h_over25 += 1
            if gh + ga <= 3:
                h2h_under35 += 1
            if gh + ga >= 4:
                h2h_over35 += 1
            if gh >= 1 and ga >= 1:
                h2h_btts += 1
    h2h_count = len(h2h_recent)
    h2h_avg_goals = round(h2h_total_goals / h2h_count, 2) if h2h_count > 0 else None

    base_info = {
        "fixture_id": fx.get("id"),
        "league_id": league_id,
        "league": f"{league_name}" + (f" ({country})" if country and country != "World" else ""),
        "is_tier1": is_tier1,
        "is_backup_league": is_backup_league,
        "is_unvetted_league": is_unvetted_league,
        "is_volatile": is_volatile,
        "is_reserve_match": is_reserve_match(home_name, away_name),
        "is_dom_cup": is_dom_cup,
        "is_major_cup": is_major_cup,
        "home_id": home_id,
        "away_id": away_id,
        "home_congested": home_cong_note,
        "away_congested": away_cong_note,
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
            "h2h_btts": h2h_btts,
            "home_goals_avg": round(h_gf_home, 2),
            "away_goals_avg": round(a_gf_away, 2),
            "home_cs_pct": int(round(h_prof["cs_rate"] * 100)) if h_prof["cs_rate"] is not None else None,
            "away_cs_pct": int(round(a_prof["cs_rate"] * 100)) if a_prof["cs_rate"] is not None else None,
            "home_unbeaten_pct": int(round(h_prof["unbeaten_rate"] * 100)) if h_prof["unbeaten_rate"] is not None else None,
            "away_unbeaten_pct": int(round(a_prof["unbeaten_rate"] * 100)) if a_prof["unbeaten_rate"] is not None else None,
            "rotation_note": (
                f"{home_name}: {home_cong_note}" if home_cong_note else
                (f"{away_name}: {away_cong_note}" if away_cong_note else None)
            ),
            "rest_note": rest_note,
            "standings_note": standings_note,
            "context_note": (pre_intel.get("intel_brief") or pre_intel.get("scout_intel")) if isinstance(pre_intel, dict) else None,
            "tactical_matchup": pre_intel.get("tactical_matchup") if isinstance(pre_intel, dict) else None,
            "scout_intel": pre_intel.get("scout_intel") if isinstance(pre_intel, dict) else None,
            "news_count": int(pre_intel.get("news_count") or 0) if isinstance(pre_intel, dict) else 0,
            "pre_intel_applied": bool(pre_intel),
            "sim_runs": SIM_RUNS,
            "sim_top_scores": [f"{hg}-{ag} (%{int(round(p*100))})" for (hg, ag), p in top5_scores[:3]],
            "sim_modal_hits": None,
        },
        "sim_ctx": {
            "intel_adj": pre_intel,
            "raw_xg_home": raw_xg_home,
            "raw_xg_away": raw_xg_away,
            "league_id": league_id,
            "is_dom_cup": is_dom_cup,
            "h_prof": h_prof,
            "a_prof": a_prof,
            "h_rest_days": h_rest_days,
            "a_rest_days": a_rest_days,
            "h_travel_tired": h_travel_tired,
            "a_travel_tired": a_travel_tired,
            "h_motiv": h_motiv,
            "a_motiv": a_motiv,
            "sim_seed": sim_seed,
            "top5_scores": top5_scores,
        },
        "safe_angles": [],
    }

    tier_bonus = 1.2 if is_tier1 else 0.0
    vol_pen = -4.0 if is_volatile else 0.0

    def safe_sweet_bonus(prob_val):
        eo = estimate_fair_odd(prob_val)
        if SAFE_SWEET_MIN <= eo <= SAFE_SWEET_MAX:
            return 7.0
        if SAFE_MIN_ODDS <= eo < SAFE_SWEET_MIN or SAFE_SWEET_MAX < eo <= SAFE_MAX_ODDS:
            return 2.5
        if eo < SAFE_MIN_ODDS:
            return -10.0
        return 0.0

    h_cs, a_cs = h_prof["cs_rate"], a_prof["cs_rate"]
    h_fts, a_fts = h_prof["fts_rate"], a_prof["fts_rate"]
    h_l5_tot = h_l5_gf + h_l5_ga
    a_l5_tot = a_l5_gf + a_l5_ga
    blowout_both = (h_prof["max_match_goals"] >= 5 and a_prof["max_match_goals"] >= 5)
    blowout_any = (h_prof["max_match_goals"] >= 5 or a_prof["max_match_goals"] >= 5)

    # =========================================================================
    # 1) 3.5 ALT (v11.5: Siki xG <= 2.45 + Patlama + Savunma Korumasi)
    # =========================================================================
    if (
        league_id not in HIGH_TEMPO_NO_UNDER_LEAGUES
        and not is_dom_cup
        and poiss["under35"] >= 0.73
        and total_xg <= 2.45
        and h_l5_tot <= 3.20
        and a_l5_tot <= 3.20
        and h2h_over35 <= 1
    ):
        weak_both_def = (
            h_cs is not None and a_cs is not None and h_cs < 0.20 and a_cs < 0.20
        )
        open_goal_fest = (
            h_cs is not None and a_cs is not None and h_cs < 0.16 and a_cs < 0.16
            and h_fts is not None and a_fts is not None and h_fts < 0.18 and a_fts < 0.18
        )
        if not open_goal_fest and not weak_both_def:
            ctrl_b = 3.0 if league_id in CONTROLLED_UNDER_LEAGUES else 0.0
            cs_fts_b = 2.5 if (
                (h_cs is not None and h_cs >= 0.34) or (a_cs is not None and a_cs >= 0.34)
                or (h_fts is not None and h_fts >= 0.30) or (a_fts is not None and a_fts >= 0.30)
            ) else 0.0
            h2h_b = 3.0 if (h2h_count >= 3 and h2h_under35 >= 3 and h2h_over35 == 0) else 0.0
            blow_pen = -5.0 if blowout_both else (-2.0 if blowout_any else 0.0)
            base_info["safe_angles"].append({
                "pick": "3.5 Alt", "pick_key": "under35",
                "prob": poiss["under35"],
                "est_odds": estimate_fair_odd(poiss["under35"]),
                "ban_safe1": blowout_both,
                "pre_score": round(poiss["under35"] * 100 + ctrl_b + cs_fts_b + h2h_b + blow_pen + safe_sweet_bonus(poiss["under35"]) + tier_bonus + vol_pen + 1.0, 2),
            })

    # =========================================================================
    # 2) 1.5 UST (v11.5: 0-0 / Beraberlik Serisi & Kontrollu Lig Korumali!)
    # =========================================================================
    is_ctrl_lg = league_id in CONTROLLED_UNDER_LEAGUES
    o15_min_prob = 0.79 if is_ctrl_lg else 0.75
    o15_min_xg = 2.80 if is_ctrl_lg else 2.55
    o15_min_gf = 2.45 if is_ctrl_lg else 2.25
    draw_stagnation_trap = (
        (h_recent_draws >= 3 or a_recent_draws >= 3)
        and (poiss["msx"] >= 0.28 or total_xg < 2.85)
    )
    if (
        poiss["over15"] >= o15_min_prob
        and total_xg >= o15_min_xg
        and max(h_form_pct, a_form_pct) >= 42
        and (h_l5_gf + a_l5_gf) >= o15_min_gf
        and not draw_stagnation_trap
    ):
        dead_attack = (h_fts is not None and a_fts is not None and h_fts >= 0.32 and a_fts >= 0.32)
        twin_walls = (h_cs is not None and a_cs is not None and h_cs >= 0.40 and a_cs >= 0.40)
        if not dead_attack and not twin_walls:
            scoring_b = 3.0 if (
                h_cs is not None and a_cs is not None and h_cs <= 0.28 and a_cs <= 0.28
                and h_fts is not None and a_fts is not None and h_fts <= 0.25 and a_fts <= 0.25
            ) else 0.0
            h2h_b = 2.5 if (h2h_count >= 3 and h2h_over25 >= 2) else 0.0
            rot_pen = -2.5 if (home_cong_note or away_cong_note) else 0.0
            ctrl_o15_pen = -2.5 if is_ctrl_lg else 0.0
            base_info["safe_angles"].append({
                "pick": "1.5 Üst", "pick_key": "over15",
                "prob": poiss["over15"],
                "est_odds": estimate_fair_odd(poiss["over15"]),
                "ban_safe1": is_ctrl_lg and total_xg < 2.95,
                "pre_score": round(poiss["over15"] * 100 + scoring_b + h2h_b + rot_pen + ctrl_o15_pen + safe_sweet_bonus(poiss["over15"]) + tier_bonus + vol_pen + 1.5, 2),
            })

    # =========================================================================
    # 2b) 2.5 UST (v11.5: Modal Skor Destekli — Ilk 5 tekrar eden skorda en az 2 tane 3+ gol!)
    # =========================================================================
    o25_m5, _, _ = compute_modal_support("over25", top5_scores)
    o25_hi_tempo_ok = (poiss["over25"] >= 0.56 and total_xg >= 2.85)
    if (
        (poiss["over25"] >= 0.59 or o25_hi_tempo_ok)
        and total_xg >= 2.75
        and o25_m5 >= 2
        and max(h_form_pct, a_form_pct) >= 45
        and (h_l5_gf + a_l5_gf) >= 2.55
    ):
        dead_attack_25 = (h_fts is not None and a_fts is not None and h_fts >= 0.35 and a_fts >= 0.35)
        twin_walls_25 = (h_cs is not None and a_cs is not None and h_cs >= 0.42 and a_cs >= 0.42)
        if not dead_attack_25 and not twin_walls_25:
            tempo_lg_b = 2.5 if league_id in HIGH_BTTS_LEAGUES else 0.0
            h2h_25_b = 3.0 if (h2h_count >= 3 and h2h_over25 >= 3) else (1.5 if (h2h_count >= 3 and h2h_over25 == 2) else 0.0)
            rot_pen = -2.5 if (home_cong_note or away_cong_note) else 0.0
            base_info["safe_angles"].append({
                "pick": "2.5 Üst", "pick_key": "over25",
                "prob": poiss["over25"],
                "est_odds": estimate_fair_odd(poiss["over25"]),
                "ban_safe1": False,
                "pre_score": round(poiss["over25"] * 100 + 3.0 + tempo_lg_b + h2h_25_b + rot_pen + safe_sweet_bonus(poiss["over25"]) + tier_bonus + vol_pen, 2),
            })

    # =========================================================================
    # 3) 2.5 ALT (v11.5 ULTRA-DAR FILTRE: Yalnizca Kontrollu 1. Ligler + xG <= 1.95 + @1.55+!)
    # =========================================================================
    raw_tot_xg = raw_xg_home + raw_xg_away
    h2h_under25_ok = (h2h_count < 3) or (h2h_avg_goals is None) or (h2h_avg_goals <= 2.35)
    if (
        league_id in UNDER25_CONTROLLED_TIER1_LEAGUES
        and not is_dom_cup
        and poiss["under25"] >= 0.62
        and total_xg <= UNDER25_MAX_XG
        and raw_tot_xg <= 2.15
        and h_def_pct >= 48 and a_def_pct >= 48
        and h_l5_tot <= 2.55 and a_l5_tot <= 2.55
        and h2h_over35 == 0
        and h2h_under25_ok
        and not blowout_any
    ):
        ctrl_b = 3.0
        cs_fts_b = 2.5 if (
            (h_cs is not None and h_cs >= 0.35) or (a_cs is not None and a_cs >= 0.35)
            or (h_fts is not None and h_fts >= 0.30) or (a_fts is not None and a_fts >= 0.30)
        ) else 0.0
        h2h_b = 3.0 if (h2h_count >= 3 and h2h_over25 <= 1) else 0.0
        base_info["safe_angles"].append({
            "pick": "2.5 Alt", "pick_key": "under25",
            "prob": poiss["under25"],
            "est_odds": estimate_fair_odd(poiss["under25"]),
            "ban_safe1": False,
            "pre_score": round(poiss["under25"] * 100 + ctrl_b + cs_fts_b + h2h_b + safe_sweet_bonus(poiss["under25"]) + tier_bonus + vol_pen + 1.5, 2),
        })

    # Formda / yenilgisiz rakip kontrolu (Lazio %73 yenilgisiz ve Trabzon %100 gibi tuzaklara karsi cifte sans freni!)
    h_opp_hot = (h_form_pct >= 70) or (len(home_form_arr) >= 4 and h_recent_losses == 0 and h_form_pct >= 60)
    a_opp_hot = (a_form_pct >= 70) or (len(away_form_arr) >= 4 and a_recent_losses == 0 and a_form_pct >= 60)

    # =========================================================================
    # 4) 1X CIFTE SANS (Evinde Kaybetmeme Hakimiyeti + Formda Rakip Freni + Piyasa Onayi)
    # =========================================================================
    min_home_unb = TIER1_HOME_UNBEATEN_MIN if is_tier1 else TIER2_HOME_UNBEATEN_MIN
    h_unb_ok = (h_prof["played"] < 4) or (h_prof["unbeaten_rate"] is not None and h_prof["unbeaten_rate"] >= min_home_unb)
    if (
        0.62 <= poiss["dc1x"] <= 0.94
        and h_form_pct >= 40
        and h_recent_losses <= 2
        and h_unb_ok
        and not a_opp_hot
    ):
        dom_b = 3.0 if (
            h_prof["unbeaten_rate"] is not None and h_prof["unbeaten_rate"] >= 0.72
            and a_prof["loss_rate"] is not None and a_prof["loss_rate"] >= 0.40
        ) else 0.0
        fts_pen = -2.5 if (h_fts is not None and h_fts >= 0.35) else 0.0
        form_b = 2.5 if h_form_pct >= a_form_pct + 10 else 0.0
        rot_pen = -2.5 if home_cong_note else 0.0
        base_info["safe_angles"].append({
            "pick": "1X Çifte Şans", "pick_key": "dc1x",
            "prob": poiss["dc1x"],
            "est_odds": estimate_fair_odd(poiss["dc1x"]),
            "ban_safe1": False,
            "pre_score": round(poiss["dc1x"] * 100 + dom_b + form_b + fts_pen + rot_pen + safe_sweet_bonus(poiss["dc1x"]) + tier_bonus + vol_pen + 2.0, 2),
        })

    allow_away_picks = (league_id not in NO_AWAY_PICK_LEAGUES)

    # =========================================================================
    # 5) X2 CIFTE SANS (Sadece 1. Liglerde + Formda Ev Sahibi Freni + Siki Deplasman Hakimiyeti!)
    # =========================================================================
    a_unb_ok = (a_prof["played"] < 4) or (a_prof["unbeaten_rate"] is not None and a_prof["unbeaten_rate"] >= 0.65)
    if (
        allow_away_picks
        and 0.66 <= poiss["dcx2"] <= 0.94
        and a_form_pct >= 58
        and a_form_pct >= (h_form_pct + 5)
        and a_recent_losses <= 1
        and a_unb_ok
        and not h_opp_hot
    ):
        dom_b = 3.0 if (
            a_prof["unbeaten_rate"] is not None and a_prof["unbeaten_rate"] >= 0.72
            and h_prof["loss_rate"] is not None and h_prof["loss_rate"] >= 0.35
        ) else 0.0
        fts_pen = -2.5 if (a_fts is not None and a_fts >= 0.30) else 0.0
        form_b = 2.5 if a_form_pct >= h_form_pct + 15 else 0.0
        rot_pen = -3.5 if away_cong_note else 0.0
        base_info["safe_angles"].append({
            "pick": "X2 Çifte Şans", "pick_key": "dcx2",
            "prob": poiss["dcx2"],
            "est_odds": estimate_fair_odd(poiss["dcx2"]),
            "ban_safe1": bool(away_cong_note),
            "pre_score": round(poiss["dcx2"] * 100 + dom_b + form_b + fts_pen + rot_pen + safe_sweet_bonus(poiss["dcx2"]) + tier_bonus + vol_pen + 1.5, 2),
        })

    # =========================================================================
    # 6) NET MS 1 / MS 2 (Saha Hakimiyeti + Rotasyon Korumali!)
    # =========================================================================
    h_win_ok = (h_prof["played"] < 4) or (
        h_prof["win_rate"] is not None and h_prof["win_rate"] >= 0.45
        and (a_prof["loss_rate"] is None or a_prof["loss_rate"] >= 0.30)
    )
    upper_dom_ms1 = (
        league_id in UPPER_MS1_LEAGUES
        and 0.49 <= poiss["ms1"] <= 0.88
        and xg_home >= 1.65
        and (xg_home - xg_away) >= 0.55
        and h_form_pct >= 47
        and h_form_pct >= (a_form_pct + 15)
        and h_recent_losses <= 1
        and h_win_ok
    )
    if (0.56 <= poiss["ms1"] <= 0.88 and h_form_pct >= 55 and h_recent_losses <= 1 and h_win_ok) or upper_dom_ms1:
        cs_b = 2.5 if (h_cs is not None and h_cs >= 0.32) else 0.0
        dom_ms1_b = 3.5 if (upper_dom_ms1 and poiss["ms1"] < 0.56) else 0.0
        rot_pen = -7.5 if home_cong_note else 0.0
        base_info["safe_angles"].append({
            "pick": "MS 1", "pick_key": "ms1",
            "prob": poiss["ms1"],
            "est_odds": estimate_fair_odd(poiss["ms1"]),
            "ban_safe1": bool(home_cong_note),
            "pre_score": round(poiss["ms1"] * 100 + cs_b + dom_ms1_b + rot_pen + safe_sweet_bonus(poiss["ms1"]) + tier_bonus + vol_pen + 3.0, 2),
        })

    huge_away_form_gap = (
        a_form_pct >= 64
        and (a_form_pct - h_form_pct) >= 28
        and xg_away >= 1.75
        and a_recent_losses <= 1
    )
    a_win_ok = (a_prof["played"] < 4) or (
        (
            a_prof["win_rate"] is not None and a_prof["win_rate"] >= 0.42
            and (h_prof["loss_rate"] is None or h_prof["loss_rate"] >= 0.28)
        )
        or (
            huge_away_form_gap
            and (a_prof["win_rate"] is None or a_prof["win_rate"] >= 0.33)
            and (a_prof["unbeaten_rate"] is None or a_prof["unbeaten_rate"] >= 0.50)
            and (h_prof["loss_rate"] is None or h_prof["loss_rate"] >= 0.22)
        )
    )
    upper_dom_ms2 = (
        league_id in UPPER_MS2_LEAGUES
        and 0.51 <= poiss["ms2"] <= 0.88
        and xg_away >= 1.65
        and (xg_away - xg_home) >= 0.55
        and a_form_pct >= 55
        and a_form_pct >= (h_form_pct + 15)
        and a_recent_losses <= 1
        and a_win_ok
    )
    if allow_away_picks and ((0.56 <= poiss["ms2"] <= 0.88 and a_form_pct >= 58 and a_recent_losses <= 1 and a_win_ok) or upper_dom_ms2):
        cs_b = 2.5 if (a_cs is not None and a_cs >= 0.32) else 0.0
        dom_ms2_b = 3.5 if (upper_dom_ms2 and poiss["ms2"] < 0.56) else 0.0
        rot_pen = -7.5 if away_cong_note else 0.0
        base_info["safe_angles"].append({
            "pick": "MS 2", "pick_key": "ms2",
            "prob": poiss["ms2"],
            "est_odds": estimate_fair_odd(poiss["ms2"]),
            "ban_safe1": bool(away_cong_note),
            "pre_score": round(poiss["ms2"] * 100 + cs_b + dom_ms2_b + rot_pen + safe_sweet_bonus(poiss["ms2"]) + tier_bonus + vol_pen + 3.0, 2),
        })

    # =========================================================================
    # 7) TEMKINLI AGIR FAVORI TERFISI (Ev/Dep 1.5 Ust & MS 1/2 & 1.5 Ust)
    # =========================================================================
    base_info["poiss_probs"] = {
        "ms1": poiss["ms1"],
        "ms2": poiss["ms2"],
        "over15": poiss["over15"],
        "over25": poiss["over25"],
        "home_over15": poiss["home_over15"],
        "away_over15": poiss["away_over15"],
        "ms1_over15": poiss["ms1_over15"],
        "ms2_over15": poiss["ms2_over15"],
        "ms1_over25": poiss["ms1_over25"],
        "ms2_over25": poiss["ms2_over25"],
        "ms1_under35": poiss["ms1_under35"],
        "ms2_under35": poiss["ms2_under35"],
        "ms1_under45": poiss["ms1_under45"],
        "ms2_under45": poiss["ms2_under45"],
    }

    # 7a) EV 1.5 UST (En temkinli kalkan: 2-2 bitse bile tutar!)
    if (
        poiss["home_over15"] >= 0.58
        and xg_home >= 1.80
        and h_l5_gf >= 1.45
        and h_form_pct >= 55
        and h_recent_losses <= 1
        and (h_fts is None or h_fts <= 0.22)
        and (a_cs is None or a_cs <= 0.33)
    ):
        rot_pen = -5.5 if home_cong_note else 0.0
        dom_b = 2.5 if (h_prof["win_rate"] is not None and h_prof["win_rate"] >= 0.55) else 0.0
        base_info["safe_angles"].append({
            "pick": "Ev 1.5 Üst", "pick_key": "home_over15",
            "prob": poiss["home_over15"],
            "est_odds": estimate_fair_odd(poiss["home_over15"]),
            "ban_safe1": bool(home_cong_note),
            "pre_score": round(poiss["home_over15"] * 100 + dom_b + rot_pen + safe_sweet_bonus(poiss["home_over15"]) + tier_bonus + vol_pen + 3.0, 2),
        })

    # 7b) DEP 1.5 UST (Yalnizca 1. Liglerde)
    if (
        allow_away_picks
        and poiss["away_over15"] >= 0.58
        and xg_away >= 1.80
        and a_l5_gf >= 1.50
        and a_form_pct >= 60
        and a_recent_losses <= 1
        and (a_fts is None or a_fts <= 0.22)
        and (h_cs is None or h_cs <= 0.33)
    ):
        rot_pen = -5.5 if away_cong_note else 0.0
        dom_b = 2.5 if (a_prof["win_rate"] is not None and a_prof["win_rate"] >= 0.55) else 0.0
        base_info["safe_angles"].append({
            "pick": "Dep 1.5 Üst", "pick_key": "away_over15",
            "prob": poiss["away_over15"],
            "est_odds": estimate_fair_odd(poiss["away_over15"]),
            "ban_safe1": bool(away_cong_note),
            "pre_score": round(poiss["away_over15"] * 100 + dom_b + rot_pen + safe_sweet_bonus(poiss["away_over15"]) + tier_bonus + vol_pen + 2.5, 2),
        })

    # 7c) MS 1 & 1.5 UST
    if (
        poiss["ms1"] >= 0.64
        and poiss["ms1_over15"] >= 0.58
        and xg_home >= 1.80
        and total_xg >= 2.45
        and h_l5_gf >= 1.45
        and h_form_pct >= 58
        and h_recent_losses <= 1
        and h_win_ok
        and (h_fts is None or h_fts <= 0.22)
    ):
        rot_pen = -7.0 if home_cong_note else 0.0
        cs_b = 2.0 if (h_cs is not None and h_cs >= 0.32) else 0.0
        base_info["safe_angles"].append({
            "pick": "MS 1 & 1.5 Üst", "pick_key": "ms1_over15",
            "prob": poiss["ms1_over15"],
            "est_odds": estimate_fair_odd(poiss["ms1_over15"]),
            "ban_safe1": bool(home_cong_note),
            "pre_score": round(poiss["ms1_over15"] * 100 + cs_b + rot_pen + safe_sweet_bonus(poiss["ms1_over15"]) + tier_bonus + vol_pen + 2.5, 2),
        })

    # 7d) MS 2 & 1.5 UST (Yalnizca 1. Liglerde)
    if (
        allow_away_picks
        and poiss["ms2"] >= 0.65
        and poiss["ms2_over15"] >= 0.58
        and xg_away >= 1.80
        and total_xg >= 2.45
        and a_l5_gf >= 1.50
        and a_form_pct >= 62
        and a_recent_losses <= 1
        and a_win_ok
        and (a_fts is None or a_fts <= 0.22)
    ):
        rot_pen = -7.0 if away_cong_note else 0.0
        cs_b = 2.0 if (a_cs is not None and a_cs >= 0.32) else 0.0
        base_info["safe_angles"].append({
            "pick": "MS 2 & 1.5 Üst", "pick_key": "ms2_over15",
            "prob": poiss["ms2_over15"],
            "est_odds": estimate_fair_odd(poiss["ms2_over15"]),
            "ban_safe1": bool(away_cong_note),
            "pre_score": round(poiss["ms2_over15"] * 100 + cs_b + rot_pen + safe_sweet_bonus(poiss["ms2_over15"]) + tier_bonus + vol_pen + 2.5, 2),
        })

    # 7e) MS 1 & 2.5 UST (Agir Ev Favorisi + Gollu Mac — or. Real Madrid, Bayern, GS — %100 Canli Oranla!)
    if (
        poiss["ms1"] >= 0.62
        and poiss["ms1_over25"] >= 0.46
        and xg_home >= 1.95
        and total_xg >= 2.85
        and h_l5_gf >= 1.50
        and h_form_pct >= 55
        and h_recent_losses <= 1
        and h_win_ok
        and (h_fts is None or h_fts <= 0.25)
    ):
        rot_pen = -6.0 if home_cong_note else 0.0
        h2h_25_b = 2.5 if (h2h_count >= 3 and h2h_over25 >= 2) else 0.0
        base_info["safe_angles"].append({
            "pick": "MS 1 & 2.5 Üst", "pick_key": "ms1_over25",
            "prob": poiss["ms1_over25"],
            "est_odds": estimate_fair_odd(poiss["ms1_over25"]),
            "ban_safe1": bool(home_cong_note),
            "pre_score": round(poiss["ms1_over25"] * 100 + 8.0 + h2h_25_b + rot_pen + safe_sweet_bonus(poiss["ms1_over25"]) + tier_bonus + vol_pen, 2),
        })

    # 7f) MS 2 & 2.5 UST (Agir Deplasman Favorisi + Gollu Mac — Yalnizca 1. Liglerde & %100 Canli Oranla!)
    if (
        allow_away_picks
        and poiss["ms2"] >= 0.62
        and poiss["ms2_over25"] >= 0.46
        and xg_away >= 1.90
        and total_xg >= 2.85
        and a_l5_gf >= 1.50
        and a_form_pct >= 60
        and a_recent_losses <= 1
        and a_win_ok
        and (a_fts is None or a_fts <= 0.25)
    ):
        rot_pen = -6.0 if away_cong_note else 0.0
        h2h_25_b = 2.5 if (h2h_count >= 3 and h2h_over25 >= 2) else 0.0
        base_info["safe_angles"].append({
            "pick": "MS 2 & 2.5 Üst", "pick_key": "ms2_over25",
            "prob": poiss["ms2_over25"],
            "est_odds": estimate_fair_odd(poiss["ms2_over25"]),
            "ban_safe1": bool(away_cong_note),
            "pre_score": round(poiss["ms2_over25"] * 100 + 8.0 + h2h_25_b + rot_pen + safe_sweet_bonus(poiss["ms2_over25"]) + tier_bonus + vol_pen, 2),
        })

    # 7g) MS 1 & 4.5 ALT (Net Ev Favorisi + Kontrollu Skor: 1-0, 2-0, 3-0, 4-0, 2-1, 3-1 — %100 Canli Oranla!)
    if (
        league_id not in HIGH_TEMPO_NO_UNDER_LEAGUES
        and not is_dom_cup
        and poiss["ms1"] >= 0.60
        and poiss["ms1_under45"] >= 0.54
        and total_xg <= 3.05
        and h_l5_tot <= 3.60
        and a_l5_tot <= 3.60
        and h_form_pct >= 55
        and h_recent_losses <= 1
        and h_win_ok
        and not blowout_both
    ):
        ctrl_b = 2.5 if league_id in CONTROLLED_UNDER_LEAGUES else 0.0
        cs_b = 2.5 if (h_cs is not None and h_cs >= 0.32) else 0.0
        rot_pen = -6.0 if home_cong_note else 0.0
        base_info["safe_angles"].append({
            "pick": "MS 1 & 4.5 Alt", "pick_key": "ms1_under45",
            "prob": poiss["ms1_under45"],
            "est_odds": estimate_fair_odd(poiss["ms1_under45"]),
            "ban_safe1": bool(home_cong_note),
            "pre_score": round(poiss["ms1_under45"] * 100 + 4.0 + ctrl_b + cs_b + rot_pen + safe_sweet_bonus(poiss["ms1_under45"]) + tier_bonus + vol_pen, 2),
        })

    # 7h) MS 2 & 4.5 ALT (Net Deplasman Favorisi + Kontrollu Skor — Yalnizca 1. Liglerde & %100 Canli Oranla!)
    if (
        allow_away_picks
        and league_id not in HIGH_TEMPO_NO_UNDER_LEAGUES
        and not is_dom_cup
        and poiss["ms2"] >= 0.60
        and poiss["ms2_under45"] >= 0.54
        and total_xg <= 3.05
        and h_l5_tot <= 3.60
        and a_l5_tot <= 3.60
        and a_form_pct >= 60
        and a_recent_losses <= 1
        and a_win_ok
        and not blowout_both
    ):
        ctrl_b = 2.5 if league_id in CONTROLLED_UNDER_LEAGUES else 0.0
        cs_b = 2.5 if (a_cs is not None and a_cs >= 0.32) else 0.0
        rot_pen = -6.0 if away_cong_note else 0.0
        base_info["safe_angles"].append({
            "pick": "MS 2 & 4.5 Alt", "pick_key": "ms2_under45",
            "prob": poiss["ms2_under45"],
            "est_odds": estimate_fair_odd(poiss["ms2_under45"]),
            "ban_safe1": bool(away_cong_note),
            "pre_score": round(poiss["ms2_under45"] * 100 + 4.0 + ctrl_b + cs_b + rot_pen + safe_sweet_bonus(poiss["ms2_under45"]) + tier_bonus + vol_pen, 2),
        })

    # 7i) MS 1 & 3.5 ALT (Net Ev Favorisi + Az Gollu Galibiyet: 1-0, 2-0, 3-0, 2-1 — %100 Canli Oranla!)
    if (
        league_id not in HIGH_TEMPO_NO_UNDER_LEAGUES
        and not is_dom_cup
        and poiss["ms1"] >= 0.56
        and poiss["ms1_under35"] >= 0.48
        and total_xg <= 2.65
        and h_l5_tot <= 3.30
        and a_l5_tot <= 3.30
        and h2h_over35 <= 1
        and h_form_pct >= 55
        and h_recent_losses <= 1
        and h_win_ok
        and not blowout_both
    ):
        ctrl_b = 3.0 if league_id in CONTROLLED_UNDER_LEAGUES else 0.0
        cs_b = 2.5 if (h_cs is not None and h_cs >= 0.32) else 0.0
        rot_pen = -6.0 if home_cong_note else 0.0
        base_info["safe_angles"].append({
            "pick": "MS 1 & 3.5 Alt", "pick_key": "ms1_under35",
            "prob": poiss["ms1_under35"],
            "est_odds": estimate_fair_odd(poiss["ms1_under35"]),
            "ban_safe1": bool(home_cong_note),
            "pre_score": round(poiss["ms1_under35"] * 100 + 8.0 + ctrl_b + cs_b + rot_pen + safe_sweet_bonus(poiss["ms1_under35"]) + tier_bonus + vol_pen, 2),
        })

    # 7j) MS 2 & 3.5 ALT (Net Deplasman Favorisi + Az Gollu Galibiyet — Yalnizca 1. Liglerde & %100 Canli Oranla!)
    if (
        allow_away_picks
        and league_id not in HIGH_TEMPO_NO_UNDER_LEAGUES
        and not is_dom_cup
        and poiss["ms2"] >= 0.58
        and poiss["ms2_under35"] >= 0.48
        and total_xg <= 2.65
        and h_l5_tot <= 3.30
        and a_l5_tot <= 3.30
        and h2h_over35 <= 1
        and a_form_pct >= 60
        and a_recent_losses <= 1
        and a_win_ok
        and not blowout_both
    ):
        ctrl_b = 3.0 if league_id in CONTROLLED_UNDER_LEAGUES else 0.0
        cs_b = 2.5 if (a_cs is not None and a_cs >= 0.32) else 0.0
        rot_pen = -6.0 if away_cong_note else 0.0
        base_info["safe_angles"].append({
            "pick": "MS 2 & 3.5 Alt", "pick_key": "ms2_under35",
            "prob": poiss["ms2_under35"],
            "est_odds": estimate_fair_odd(poiss["ms2_under35"]),
            "ban_safe1": bool(away_cong_note),
            "pre_score": round(poiss["ms2_under35"] * 100 + 8.0 + ctrl_b + cs_b + rot_pen + safe_sweet_bonus(poiss["ms2_under35"]) + tier_bonus + vol_pen, 2),
        })

    # =========================================================================
    # 8) KG VAR (v11.5: Ozguven Cokusu / Olu Form Kilidi + 72s Yorgunluk + Hedef Baskisi!)
    # =========================================================================
    h_form_alive = (h_form_pct >= 38) or (h_form_pct >= 34 and h_l5_gf >= 1.35)
    a_form_alive = (a_form_pct >= 38) or (a_form_pct >= 34 and a_l5_gf >= 1.35)
    if (
        poiss["btts_yes"] >= 0.55
        and xg_home >= 1.12
        and xg_away >= 1.00
        and total_xg >= 2.45
        and h_l5_gf >= 0.95
        and a_l5_gf >= 0.90
        and h_l5_ga >= 0.80
        and a_l5_ga >= 0.80
        and h_form_alive
        and a_form_alive
    ):
        cs_wall = (h_cs is not None and h_cs > 0.40) or (a_cs is not None and a_cs > 0.40)
        h_toothless = (h_fts is not None) and (h_fts > 0.50 or (h_fts > 0.35 and (xg_home < 1.30 or h_l5_gf < 1.15)))
        a_toothless = (a_fts is not None) and (a_fts > 0.50 or (a_fts > 0.35 and (xg_away < 1.20 or a_l5_gf < 1.10)))
        toothless = h_toothless or a_toothless
        if not cs_wall and not toothless:
            btts_league_b = 2.5 if league_id in HIGH_BTTS_LEAGUES else 0.0
            open_both_b = 3.5 if (
                h_cs is not None and a_cs is not None and h_cs <= 0.25 and a_cs <= 0.25
                and h_fts is not None and a_fts is not None and h_fts <= 0.22 and a_fts <= 0.22
            ) else 0.0
            if h2h_count >= 3 and h2h_avg_goals is not None and h2h_avg_goals < 2.20:
                h2h_b = -2.5
            else:
                h2h_b = 3.5 if (h2h_count >= 3 and h2h_btts >= 3) else (1.5 if (h2h_count >= 3 and h2h_btts == 2) else 0.0)
            rot_pen = -3.0 if (home_cong_note or away_cong_note) else 0.0
            both_tired_pen = -4.0 if (h_rest_days and a_rest_days and h_rest_days <= 3 and a_rest_days <= 3) else 0.0
            releg_lock_pen = -4.0 if (a_motiv == "relegation_fight" and h_motiv in ("title_race", "euro_playoff")) else 0.0
            est_b = estimate_fair_odd(poiss["btts_yes"])
            btts_sweet_b = 6.0 if (BTTS_SWEET_MIN <= est_b <= BTTS_SWEET_MAX) else (2.0 if BTTS_MIN_ODDS <= est_b <= BTTS_MAX_ODDS else 0.0)
            base_info["safe_angles"].append({
                "pick": "KG Var", "pick_key": "btts_yes",
                "prob": poiss["btts_yes"],
                "est_odds": est_b,
                "ban_safe1": bool(both_tired_pen < 0 or releg_lock_pen < 0),
                "pre_score": round(poiss["btts_yes"] * 100 + 8.0 + btts_league_b + open_both_b + h2h_b + btts_sweet_b + rot_pen + both_tired_pen + releg_lock_pen + tier_bonus + vol_pen, 2),
            })

    for ang in base_info["safe_angles"]:
        pk_a = ang["pick_key"]
        if pk_a in ("ms1", "dc1x", "ms1_over15", "ms1_over25", "ms1_under35", "ms1_under45") and h_rest_days and h_rest_days <= 3 and (not a_rest_days or a_rest_days >= 4):
            ang["pre_score"] = round(ang["pre_score"] - 3.5, 2)
            if pk_a == "ms1":
                ang["ban_safe1"] = True
        elif pk_a in ("ms2", "dcx2", "ms2_over15", "ms2_over25", "ms2_under35", "ms2_under45") and a_rest_days and a_rest_days <= 3 and (not h_rest_days or h_rest_days >= 4):
            ang["pre_score"] = round(ang["pre_score"] - 3.5, 2)
            if pk_a == "ms2":
                ang["ban_safe1"] = True
        elif pk_a == "over25":
            if h_rest_days and a_rest_days and h_rest_days <= 3 and a_rest_days <= 3:
                ang["pre_score"] = round(ang["pre_score"] - 3.0, 2)
            if (h_form_pct <= 20 and h_l5_gf < 0.90) or (a_form_pct <= 20 and a_l5_gf < 0.90):
                ang["pre_score"] = round(ang["pre_score"] - 3.5, 2)
                ang["ban_safe1"] = True
        if pk_a in ("ms1", "ms2") and h_motiv == "midtable_safe" and a_motiv == "midtable_safe":
            ang["pre_score"] = round(ang["pre_score"] - 2.5, 2)

        mh5, mmass, mh3 = compute_modal_support(ang["pick_key"], top5_scores)
        ang["modal_hits"] = mh5
        ang["modal_mass"] = mmass
        ang["modal_top3"] = mh3
        # En cok tekrar eden ilk 5 skoru kapsayan kontrol marketlerine senaryo tutarliligi bonusu
        if mh5 >= 4:
            ang["pre_score"] = round(ang["pre_score"] + 2.5, 2)
        elif mh5 == 3 and ang["pick_key"] in ("ms1", "ms2"):
            ang["pre_score"] = round(ang["pre_score"] + 2.0, 2)
        elif mh5 <= 1 and ang["pick_key"] == "over25":
            ang["pre_score"] = round(ang["pre_score"] - 4.0, 2)
            ang["ban_safe1"] = True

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


def _derive_anchored_promoted_odd(pk, market_odds_dict, match_info):
    """
    Canli Iddaa/Nesine ana bulteninde alt market (Ev 1.5 Ust / MS 1 & 1.5 Ust) dogrudan
    yer almiyorsa, ayni macin CANLI Iddaa MS 1/2 ve 1.5/2.5 Ust oranlarindan piyasa onayli
    yasal oran turetir. Piyasa bu takimi gercekten agir favori gormuyorsa (ms1 > 1.38 gibi)
    None dondurerek sahte favorileri engeller!
    """
    pp = match_info.get("poiss_probs") or {}
    o_ms1 = market_odds_dict.get("ms1")
    o_ms2 = market_odds_dict.get("ms2")
    o_o15 = market_odds_dict.get("over15")
    o_o25 = market_odds_dict.get("over25")

    if pk in ("home_over15", "ms1_over15"):
        if o_ms1 is None:
            return None, None
        # Piyasa onayi: Gercekten guclu ev favorisi mi ve mac gollu mu?
        max_ms = 1.46 if pk == "home_over15" else 1.40
        if o_ms1 > max_ms:
            return None, None
        if o_o15 is not None and o_o15 > 1.28:
            return None, None
        if o_o25 is not None and o_o25 > 1.90:
            return None, None

        mkt_p_ms = min(0.93, IDDAA_PAYOUT_FOR_IMPLIED / o_ms1)
        mkt_p_o15 = min(0.94, IDDAA_PAYOUT_FOR_IMPLIED / o_o15) if o_o15 else min(0.90, max(0.75, (IDDAA_PAYOUT_FOR_IMPLIED / o_o25) + 0.22) if o_o25 else 0.82)
        raw_ms = max(0.25, pp.get("ms1", 0.72))

        if pk == "ms1_over15":
            cond_ratio = max(0.76, min(0.91, pp.get("ms1_over15", raw_ms * 0.85) / raw_ms))
            mkt_prob = min(mkt_p_ms * cond_ratio, mkt_p_o15 - 0.03, mkt_p_ms - 0.04)
            derived_odd = round(max(o_ms1 + 0.09, IDDAA_MODEL_PAYOUT / max(0.40, mkt_prob)), 2)
            return derived_odd, mkt_prob
        else:
            # home_over15: favorinin >=2 gol atma olasiligini canli MS1 + 2.5 Ust piyasasina cipala
            poiss_h15 = pp.get("home_over15", 0.65)
            ratio_h = max(0.78, min(1.02, poiss_h15 / raw_ms))
            mkt_prob = min(0.86, mkt_p_ms * ratio_h, mkt_p_o15 - 0.02)
            if o_o25 is not None:
                # Piyasa 2.5 Ust'e dusuk olasilik veriyorsa Ev 1.5 Ust'u asiri iyimser tutma
                mkt_p_o25 = min(0.86, IDDAA_PAYOUT_FOR_IMPLIED / o_o25)
                mkt_prob = min(mkt_prob, mkt_p_o25 + 0.14)
            derived_odd = round(max(1.12, IDDAA_MODEL_PAYOUT / max(0.40, mkt_prob)), 2)
            return derived_odd, mkt_prob

    if pk in ("away_over15", "ms2_over15"):
        if o_ms2 is None:
            return None, None
        max_ms = 1.48 if pk == "away_over15" else 1.42
        if o_ms2 > max_ms:
            return None, None
        if o_o15 is not None and o_o15 > 1.28:
            return None, None
        if o_o25 is not None and o_o25 > 1.90:
            return None, None

        mkt_p_ms = min(0.93, IDDAA_PAYOUT_FOR_IMPLIED / o_ms2)
        mkt_p_o15 = min(0.94, IDDAA_PAYOUT_FOR_IMPLIED / o_o15) if o_o15 else min(0.90, max(0.75, (IDDAA_PAYOUT_FOR_IMPLIED / o_o25) + 0.22) if o_o25 else 0.82)
        raw_ms = max(0.25, pp.get("ms2", 0.70))

        if pk == "ms2_over15":
            cond_ratio = max(0.76, min(0.91, pp.get("ms2_over15", raw_ms * 0.85) / raw_ms))
            mkt_prob = min(mkt_p_ms * cond_ratio, mkt_p_o15 - 0.03, mkt_p_ms - 0.04)
            derived_odd = round(max(o_ms2 + 0.09, IDDAA_MODEL_PAYOUT / max(0.40, mkt_prob)), 2)
            return derived_odd, mkt_prob
        else:
            poiss_a15 = pp.get("away_over15", 0.64)
            ratio_a = max(0.78, min(1.02, poiss_a15 / raw_ms))
            mkt_prob = min(0.85, mkt_p_ms * ratio_a, mkt_p_o15 - 0.02)
            if o_o25 is not None:
                mkt_p_o25 = min(0.86, IDDAA_PAYOUT_FOR_IMPLIED / o_o25)
                mkt_prob = min(mkt_prob, mkt_p_o25 + 0.14)
            derived_odd = round(max(1.12, IDDAA_MODEL_PAYOUT / max(0.40, mkt_prob)), 2)
            return derived_odd, mkt_prob

    return None, None


def score_safe_angle_with_market(angle, market_odds_dict, match_info, is_live_iddaa=False, min_score_floor=None, karne_cal=None):
    """
    v8.4 SIKI PIYASA KILIDI:
    1) Canli piyasa orani olmayan (saf 'Model') HICBIR secim gecemez.
    2) Deplasman (X2 / MS 2) icin canli 1-X-2 piyasasinda deplasman net favori olmali (MS2 < MS1 ve X2 icin MS2 <= 2.05).
    3) Minimum uzlasma olasiligi ve kalite tabanini gecmeyen secimler elenir.
    """
    if not market_odds_dict:
        return None

    pk = angle["pick_key"]
    is_btts = (pk == "btts_yes")
    is_combo_tight = pk in ("ms1_over25", "ms2_over25", "ms1_under35", "ms2_under35")
    is_combo_u45 = pk in ("ms1_under45", "ms2_under45")
    is_promoted = pk in (
        "home_over15", "away_over15", "ms1_over15", "ms2_over15",
        "ms1_over25", "ms2_over25", "ms1_under35", "ms2_under35", "ms1_under45", "ms2_under45",
    )

    # Deplasman tarafi yasakli liglerde ek guvenlik kilidi
    if pk in ("dcx2", "ms2", "away_over15", "ms2_over15", "ms2_over25", "ms2_under35", "ms2_under45") and (match_info.get("league_id") in NO_AWAY_PICK_LEAGUES):
        return None
    if pk in ("under35", "under25", "ms1_under35", "ms2_under35", "ms1_under45", "ms2_under45") and (match_info.get("league_id") in HIGH_TEMPO_NO_UNDER_LEAGUES or match_info.get("is_dom_cup")):
        return None
    if pk == "under25":
        m_u25 = match_info.get("metrics") or {}
        tot_xg_u25 = safe_float(m_u25.get("xg_home"), 1.5) + safe_float(m_u25.get("xg_away"), 1.5)
        if match_info.get("league_id") not in UNDER25_CONTROLLED_TIER1_LEAGUES or tot_xg_u25 > UNDER25_MAX_XG:
            return None

    # DEPLASMAN PIYASA FAVORISI & CIFTE SANS ANA 1-X-2 KILIDI (Kilit 2)
    o_ms1 = market_odds_dict.get("ms1")
    o_msx = market_odds_dict.get("msx")
    o_ms2 = market_odds_dict.get("ms2")
    if pk == "dcx2":
        if o_ms1 is None or o_msx is None or o_ms2 is None or o_ms2 >= o_ms1 or o_ms2 > AWAY_DC_MAX_MS2_ODD:
            return None
    elif pk == "ms2":
        if o_ms1 is None or o_ms2 is None or o_ms2 >= o_ms1:
            return None
    elif pk == "dc1x":
        if o_ms1 is None or o_msx is None or o_ms2 is None or o_ms1 > HOME_DC_MAX_MS1_ODD:
            return None

    real_odd = market_odds_dict.get(pk)
    anchored_mkt_prob = None

    if real_odd is not None:
        odd = real_odd
        src = "piyasa"
    else:
        # v8.13 KATI KURAL: Resmi kuponlarda canli piyasa orani olmayan (sentetik 'Model' turetme dahil)
        # HICBIR market (Dep 1.5 Ust @1.14 gibi legalde bulunmayan oranlar) kabul edilmez!
        return None

    min_o = UNDER25_MIN_ODDS if pk == "under25" else (BTTS_MIN_ODDS if is_btts else SAFE_MIN_ODDS)
    max_o = BTTS_MAX_ODDS if is_btts else (COMBO25_MAX_ODDS if is_combo_tight else SAFE_MAX_ODDS)
    sweet_min = BTTS_SWEET_MIN if is_btts else SAFE_SWEET_MIN
    sweet_max = BTTS_SWEET_MAX if is_btts else (1.62 if is_combo_tight else SAFE_SWEET_MAX)
    min_mkt_p = BTTS_MIN_MARKET_TRUE_PROB if is_btts else (0.50 if is_combo_tight else MIN_MARKET_TRUE_PROB)

    if odd < min_o or odd > max_o:
        return None

    model_prob = angle["prob"]
    # Kilit 3: Model 1X/X2 ihtimali %90+ iken piyasa @1.20+ veriyorsa sahte/sizan market sayip reddet!
    if pk in ("dc1x", "dcx2") and model_prob >= 0.90 and odd >= 1.20:
        return None
    is_uefa_or_cup = (
        match_info.get("league_id") in UEFA_COMPETITIONS
        or match_info.get("league_id") in MAJOR_DOMESTIC_CUPS
        or bool(match_info.get("is_dom_cup"))
    )
    mkt_weight = UEFA_MARKET_WEIGHT if is_uefa_or_cup else 0.55
    mdl_weight = 1.0 - mkt_weight
    max_overconf = 0.22 if pk == "under25" else ((0.13 if is_btts else UEFA_MAX_MODEL_OVERCONFIDENCE) if is_uefa_or_cup else (0.16 if is_btts else MAX_MODEL_OVERCONFIDENCE))

    if src == "piyasa":
        market_prob = min(0.95, IDDAA_PAYOUT_FOR_IMPLIED / odd)
        if market_prob < min_mkt_p:
            return None
        if (model_prob - market_prob) > max_overconf:
            return None
        # v11.5 SISIK FAVORI KORUMASI: Piyasa MS 1/2'yi asiri dusuk oranla sisirirken simulasyon inanmiyorsa (>%11 fark) ele!
        if pk in ("ms1", "ms2") and (market_prob - model_prob) > MAX_MARKET_FAV_OVERHYPE:
            return None

        consensus_prob = (mkt_weight * market_prob) + (mdl_weight * model_prob)
        gap = abs(model_prob - market_prob)
        agreement_bonus = max(0.0, 6.0 - (gap * 45.0))
        live_bonus = 5.0 if is_live_iddaa else 2.5
    else:
        # Canli Iddaa MS + Alt/Ust ile piyasa onayi alinmis terfi secimi
        if anchored_mkt_prob is None or anchored_mkt_prob < min_mkt_p:
            return None
        if (model_prob - anchored_mkt_prob) > max_overconf:
            return None
        if pk in ("ms1", "ms2") and (anchored_mkt_prob - model_prob) > MAX_MARKET_FAV_OVERHYPE:
            return None

        consensus_prob = (mkt_weight * anchored_mkt_prob) + (mdl_weight * model_prob)
        gap = abs(model_prob - anchored_mkt_prob)
        agreement_bonus = max(0.0, 5.0 - (gap * 45.0))
        live_bonus = 3.5 if is_live_iddaa else 1.5

    # Minimum uzlasma olasiligi esigi (v11.5: 1.26-1.85 deger bandi uyumlu)
    m_hits = int(angle.get("modal_hits", 2))
    m_top3 = int(angle.get("modal_top3", 1))
    if is_btts:
        min_cons = MIN_BTTS_CONSENSUS_PROB
    elif is_combo_tight:
        min_cons = 0.50
    elif is_combo_u45:
        min_cons = 0.56
    elif pk in ("over15", "under35"):
        min_cons = 0.72 if m_hits >= 4 else 0.74
    elif pk == "under25":
        min_cons = 0.55
    elif pk == "ms1":
        if match_info.get("league_id") in UPPER_MS1_LEAGUES and 1.38 <= odd <= 1.78:
            min_cons = 0.52
        else:
            min_cons = 0.55 if (m_top3 >= 2 and odd >= 1.38) else 0.58
    elif pk == "ms2":
        if match_info.get("league_id") in UPPER_MS2_LEAGUES and 1.38 <= odd <= 1.80:
            min_cons = 0.53
        else:
            min_cons = 0.55 if (m_top3 >= 2 and odd >= 1.38) else 0.58
    elif pk == "over25":
        min_cons = 0.56 if odd >= 1.40 else MIN_CONSENSUS_PROB
    else:
        min_cons = MIN_CONSENSUS_PROB
    if consensus_prob < min_cons:
        return None

    # pre_score icindeki tier_bonus ve vol_pen'i cikarip tek sefer uygula
    pre_tier_val = 1.2 if match_info.get("is_tier1") else 0.0
    pre_tv_in_angle = pre_tier_val + (-4.0 if match_info.get("is_volatile") else 0.0)
    raw_delta = angle["pre_score"] - (model_prob * 100.0) - pre_tv_in_angle - (8.0 if (is_btts or is_combo_tight) else (4.0 if is_combo_u45 else 0.0))
    profile_delta = max(-9.0, min(8.0, raw_delta * 0.45))

    # v11.5 DEGER (VALUE / EDGE) BONUSU: Sadece dusuk orani degil, risk/odul dengesi iyi olan maci odullendir!
    ev_val = (model_prob * odd) - 1.0
    if ev_val >= 0.00:
        value_bonus = 4.5
    elif ev_val >= -0.05:
        value_bonus = 3.0
    elif ev_val >= -0.09:
        value_bonus = 1.5
    elif ev_val < -0.14:
        value_bonus = -3.0
    else:
        value_bonus = 0.0

    sweet_bonus = 5.0 if (sweet_min <= odd <= sweet_max) else (1.5 if odd >= SAFE_MIN_ODDS else 0.0)
    is_btts_coupon_pool = (min_score_floor is not None and min_score_floor <= MIN_BTTS_COUPON_SCORE)
    btts_parity_bonus = 0.0
    if is_btts and src == "piyasa":
        if is_btts_coupon_pool:
            if consensus_prob >= 0.62:
                btts_parity_bonus = 5.5
            elif consensus_prob >= 0.58:
                btts_parity_bonus = 4.0
            else:
                btts_parity_bonus = 2.5
        else:
            if consensus_prob >= 0.63:
                btts_parity_bonus = 2.5
            elif consensus_prob >= 0.59:
                btts_parity_bonus = 1.0
    elif is_combo_tight and src == "piyasa":
        btts_parity_bonus = 6.0 if consensus_prob >= 0.56 else 4.0
    elif is_combo_u45 and src == "piyasa":
        btts_parity_bonus = 4.0 if consensus_prob >= 0.60 else 2.5

    # v11.5: Alt ligler elenmez! Sadece hafif 1. lig istikrar farki (+1.2 vs 0.0)
    tier_bonus = 1.2 if match_info.get("is_tier1") else 0.0
    vol_pen = -4.0 if match_info.get("is_volatile") else 0.0

    # v11.5 Karne Geri Bildirim Kalibrasyonu
    cal_adj = 0.0
    if karne_cal:
        cal_adj += (karne_cal.get("market_adj") or {}).get(pk, 0.0)
        cal_adj += (karne_cal.get("league_adj") or {}).get(match_info.get("league", ""), 0.0)

    modal_bonus = 0.0
    if m_hits >= 4:
        modal_bonus = 3.0
    elif m_hits == 3:
        modal_bonus = 1.5
    elif pk == "over25" and m_hits <= 1:
        modal_bonus = -3.5

    confidence = int(round(min(89, max(52, consensus_prob * 100.0))))
    final_score = round(
        (consensus_prob * 100.0)
        + agreement_bonus + live_bonus + sweet_bonus + value_bonus
        + btts_parity_bonus + modal_bonus + tier_bonus + vol_pen + cal_adj + profile_delta,
        2,
    )

    score_floor = MIN_SAFE2_SCORE if min_score_floor is None else min_score_floor
    if final_score < score_floor:
        return None

    out = dict(angle)
    out["odds"] = odd
    out["odds_source"] = src
    out["consensus_prob"] = round(consensus_prob, 3)
    out["confidence"] = confidence
    out["final_score"] = final_score
    out["ev_val"] = round(ev_val, 3)
    # v11.5 SAGLAM 1 KONTROL KILITLERI (Lig ayrimi YOK — sartlari saglayan her lig girebilir!):
    if is_btts and (not is_btts_coupon_pool) and consensus_prob < 0.62:
        out["ban_safe1"] = True
    if pk == "over25" and (consensus_prob < 0.63 or m_hits < 2):
        out["ban_safe1"] = True
    return out


def build_final_pick(match_info, angle, market_odds_dict):
    conf = angle["confidence"]
    risk = "Çok Sağlam" if conf >= 76 else "Düşük Risk"

    metrics_copy = dict(match_info["metrics"])
    if market_odds_dict.get("under35"):
        metrics_copy["odd_under35"] = market_odds_dict["under35"]
    metrics_copy["sim_modal_hits"] = angle.get("modal_hits")
    metrics_copy["sim_prob_pick"] = int(round((angle.get("prob") or 0.0) * 100))

    return {
        "fixture_id": match_info["fixture_id"],
        "_sim_ctx": match_info.get("sim_ctx"),
        "_m_odds": market_odds_dict,
        "league_id": match_info["league_id"],
        "league": match_info["league"],
        "home_id": match_info.get("home_id"),
        "away_id": match_info.get("away_id"),
        "is_tier1": match_info.get("is_tier1", True),
        "is_volatile": match_info.get("is_volatile", False),
        "ban_safe1": bool(angle.get("ban_safe1", False)),
        "kickoff": match_info["kickoff"],
        "kickoff_ts": match_info.get("kickoff_ts") or 0,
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
        "injury_checked": False,
        "analysis": "",
    }



def _diagnose_market_stage_for_angle(ang, lid, market_odds_dict, poiss_probs_map):
    """Tek bir acinin resmi piyasa/oran/uzlasma asamasinda neden elendigini dondurur."""
    pk = ang["pick_key"]
    lbl = ang["pick"]
    is_btts = (pk == "btts_yes")
    is_combo_tight = pk in ("ms1_over25", "ms2_over25", "ms1_under35", "ms2_under35")
    is_combo_u45 = pk in ("ms1_under45", "ms2_under45")
    is_promoted = pk in (
        "home_over15", "away_over15", "ms1_over15", "ms2_over15",
        "ms1_over25", "ms2_over25", "ms1_under35", "ms2_under35", "ms1_under45", "ms2_under45",
    )
    is_uefa_or_cup = (lid in UEFA_COMPETITIONS) or (lid in UEFA_AND_CUP_LEAGUES)
    mkt_weight = UEFA_MARKET_WEIGHT if is_uefa_or_cup else 0.55
    mdl_weight = 1.0 - mkt_weight
    max_overconf = 0.22 if pk == "under25" else ((0.13 if is_btts else UEFA_MAX_MODEL_OVERCONFIDENCE) if is_uefa_or_cup else (0.16 if is_btts else MAX_MODEL_OVERCONFIDENCE))

    if pk in ("dcx2", "ms2", "away_over15", "ms2_over15", "ms2_over25", "ms2_under35", "ms2_under45") and lid in NO_AWAY_PICK_LEAGUES:
        return f"{lbl}: Konferans Ligi / alt lig deplasman yasağı"

    o_ms1 = market_odds_dict.get("ms1")
    o_msx = market_odds_dict.get("msx")
    o_ms2 = market_odds_dict.get("ms2")
    if pk in ("dc1x", "dcx2") and (o_ms1 is None or o_msx is None or o_ms2 is None):
        return f"{lbl}: Ana Maç Sonucu (1-X-2) bültende açık değil"
    if pk == "dcx2" and (o_ms2 >= o_ms1 or o_ms2 > AWAY_DC_MAX_MS2_ODD):
        return f"X2: Deplasman net piyasa favorisi değil (MS2 @{o_ms2:.2f})"
    if pk in ("ms1", "ms2") and (o_ms1 is None or o_ms2 is None):
        return f"{lbl}: Ana Maç Sonucu (1-X-2) bültende açık değil"
    if pk == "ms2" and o_ms2 >= o_ms1:
        return "MS 2: Deplasman piyasada favori değil"
    if pk == "dc1x" and o_ms1 > HOME_DC_MAX_MS1_ODD:
        return f"1X: Ev sahibi piyasada zayıf görülüyor (MS1 @{o_ms1:.2f})"

    real_odd = market_odds_dict.get(pk)
    if real_odd is None:
        if pk == "over15":
            return "1.5 Üst: Yasal ön bültende açılmadı (düşük oran)"
        if pk in ("dc1x", "dcx2"):
            return f"{lbl}: Yasal bültende oynanabilir oran (< 1.12) açılmadı"
        return f"{lbl}: Yasal ön bültende oranı bulunamadı"
    else:
        odd = real_odd
        mkt_p = min(0.95, IDDAA_PAYOUT_FOR_IMPLIED / odd)

    if pk in ("dc1x", "dcx2") and ang["prob"] >= 0.90 and odd >= 1.20:
        return f"{lbl}: Piyasa oranı (@{odd:.2f}) modelle uyumsuz (sahte market koruması)"

    min_o = UNDER25_MIN_ODDS if pk == "under25" else (BTTS_MIN_ODDS if is_btts else SAFE_MIN_ODDS)
    max_o = BTTS_MAX_ODDS if is_btts else (COMBO25_MAX_ODDS if is_combo_tight else SAFE_MAX_ODDS)
    if odd < min_o:
        return f"{lbl} oranı @{odd:.2f} (< {min_o:.2f} taban)"
    if odd > max_o:
        return f"{lbl} oranı @{odd:.2f} (> {max_o:.2f} tavan)"

    min_mkt_p = BTTS_MIN_MARKET_TRUE_PROB if is_btts else (0.50 if is_combo_tight else MIN_MARKET_TRUE_PROB)
    if mkt_p < min_mkt_p:
        return f"{lbl}: Piyasa ihtimali {_fmt_below_pct(mkt_p, int(round(min_mkt_p*100)))} (< %{int(round(min_mkt_p*100))} eşiği)"

    diff = ang["prob"] - mkt_p
    if diff > max_overconf:
        return f"{lbl}: Model–Piyasa sapması %{int(round(diff*100))} (> %{int(round(max_overconf*100))} kilidi)"
    if pk in ("ms1", "ms2") and (mkt_p - ang["prob"]) > MAX_MARKET_FAV_OVERHYPE:
        return f"{lbl}: Şişik favori koruması — piyasa %{int(round(mkt_p*100))} vs simülasyon %{int(round(ang['prob']*100))}"

    cons = (mkt_weight * mkt_p) + (mdl_weight * ang["prob"])
    if is_btts:
        min_cons = MIN_BTTS_CONSENSUS_PROB
    elif is_combo_tight:
        min_cons = 0.50
    elif is_combo_u45:
        min_cons = 0.56
    elif pk in ("over15", "under35"):
        min_cons = 0.74
    elif pk == "under25":
        min_cons = 0.55
    elif pk == "ms1" and lid in UPPER_MS1_LEAGUES and 1.38 <= odd <= 1.78:
        min_cons = 0.52
    elif pk == "ms2" and lid in UPPER_MS2_LEAGUES and 1.38 <= odd <= 1.80:
        min_cons = 0.53
    elif pk == "over25" and odd >= 1.40:
        min_cons = 0.56
    else:
        min_cons = MIN_CONSENSUS_PROB
    if cons < min_cons:
        return f"{lbl}: Uzlaşma olasılığı {_fmt_below_pct(cons, int(round(min_cons*100)))} (< %{int(round(min_cons*100))} eşiği)"

    return f"{lbl}: Kalite tabanı ({MIN_SAFE2_SCORE:.0f}) altında kaldı"


def diagnose_strict_rejection(info, market_odds_dict, is_live_iddaa=False):
    """
    Bir macin neden resmi SAĞLAM kupon filtresini gecemedigini aciklar.
    Canli piyasa orani bulunan acilara oncelik verir ki bultende acilmayan bir 1.5 Ust
    yuzunden asil sebep gizlenmesin.
    """
    if not market_odds_dict:
        return "Canlı İddaa/piyasa oranı eşleşmedi"
    angles = info.get("safe_angles") or []
    if not angles:
        return "Sıkı ön istatistik eşiklerini geçemedi"

    lid = info.get("league_id")
    poiss_map = info.get("poiss_probs") or {}

    # Once canli piyasa orani olan en iyi aciyi sec; hicbirinde yoksa angles[0]'a don
    chosen_ang = angles[0]
    for ang in angles:
        if market_odds_dict.get(ang["pick_key"]) is not None:
            chosen_ang = ang
            break

    return _diagnose_market_stage_for_angle(chosen_ang, lid, market_odds_dict, poiss_map)


def diagnose_radar_pick_rejection(best_lean, ctx, market_odds_dict, existing_reason):
    """
    Radar kartinda gosterilen TAM O SECIMIN (or. KG Var @1.49, 1X @1.24, MS 1 @1.35)
    neden resmi SAĞLAM kuponlara giremedigini acik ve tutarli Turkce gerekceyle uretir.
    """
    # Kuresel / secim sonrasi sebepler (sakatlik, ilk 6 siniri, oran eslesmeme) aynen korunur
    preserve_markers = (
        "Sakatlık/eksik kadro",
        "Konferans Ligi 3 maç sınırı",
        "İlk 6 kupon sıralamasının",
        "Resmi kupon sıralamasının",
        "Canlı İddaa/piyasa oranı eşleşmedi",
        "Rezerv/B takım",
        "KG Var Özel (4'lü) kuponuna ayrıldı",
        "Gemini Jüri Vetosu:",
        "Editör Masası Vetosu:",
        "Editör Masası Uyarısı:",
        "Riskli Bulundu (Kupon Dışı):",
        "Editör Risk Uyarısı:",
        "Dar gün yedek lig taraması (yalnızca Radar)",
        "3./4. alt lig maçı (yalnızca Radar)",
    )
    if existing_reason and any(m in existing_reason for m in preserve_markers):
        return existing_reason

    if not market_odds_dict:
        return "Canlı İddaa/piyasa oranı eşleşmedi"

    pk = best_lean["pick_key"]
    lbl = best_lean["pick"]
    lid = ctx["league_id"]
    poiss = ctx["poiss"]
    xg_h, xg_a, tot_xg = ctx["xg_home"], ctx["xg_away"], ctx["total_xg"]
    h_form, a_form = ctx["h_form_pct"], ctx["a_form_pct"]
    h_def, a_def = ctx["h_def_pct"], ctx["a_def_pct"]
    h_l5_gf, h_l5_ga = ctx["h_l5_gf"], ctx["h_l5_ga"]
    a_l5_gf, a_l5_ga = ctx["a_l5_gf"], ctx["a_l5_ga"]
    h_l5_tot, a_l5_tot = h_l5_gf + h_l5_ga, a_l5_gf + a_l5_ga
    h_losses, a_losses = ctx["h_recent_losses"], ctx["a_recent_losses"]
    h_prof, a_prof = ctx["h_prof"], ctx["a_prof"]
    h_cs, a_cs = h_prof["cs_rate"], a_prof["cs_rate"]
    h_fts, a_fts = h_prof["fts_rate"], a_prof["fts_rate"]
    h2h_over35 = ctx["h2h_over35"]

    h_len_f = ctx.get("h_form_len", 0)
    a_len_f = ctx.get("a_form_len", 0)
    h_opp_hot = (h_form >= 70) or (h_len_f >= 4 and h_losses == 0 and h_form >= 60)
    a_opp_hot = (a_form >= 70) or (a_len_f >= 4 and a_losses == 0 and a_form >= 60)

    # 1) Secilen radar marketinin resmi ON-ISTATISTIK kilitlerine takilip takilmadigini kontrol et
    if pk == "btts_yes":
        if not ((h_form >= 38) or (h_form >= 34 and h_l5_gf >= 1.35)):
            return f"KG Var: Ev sahibi özgüven/form çöküşü (%{int(round(h_form))} < %38 eşiği)"
        if not ((a_form >= 38) or (a_form >= 34 and a_l5_gf >= 1.35)):
            return f"KG Var: Deplasman özgüven/form çöküşü (%{int(round(a_form))} < %38 eşiği)"
        if poiss["btts_yes"] < 0.55:
            return f"KG Var: Model ihtimali {_fmt_below_pct(poiss['btts_yes'], 55)} (< %55 eşiği)"
        if xg_h < 1.10 or xg_a < 0.98 or tot_xg < 2.42:
            return f"KG Var: İki taraflı gol beklentisi (xG {xg_h:.2f}–{xg_a:.2f}) eşik altında"
        if h_l5_gf < 0.90:
            return f"KG Var: Ev sahibi son 5 maç gol üretimi düşük ({h_l5_gf:.2f} < 0.90)"
        if a_l5_gf < 0.85:
            return f"KG Var: Deplasman son 5 maç gol üretimi düşük ({a_l5_gf:.2f} < 0.85)"
        if h_l5_ga < 0.75 or a_l5_ga < 0.75:
            return "KG Var: Takımlardan biri son 5 maçta çok az gol yiyor (< 0.75)"
        if (h_cs is not None and h_cs > 0.40) or (a_cs is not None and a_cs > 0.40):
            hi_cs = int(round(max(h_cs or 0.0, a_cs or 0.0) * 100))
            return f"KG Var: Gol yememe (duvar savunma) oranı %{hi_cs} (> %40 sınırı)"
        h_tless = (h_fts is not None) and (h_fts > 0.55 or (h_fts > 0.35 and (xg_h < 1.28 or h_l5_gf < 1.15)))
        a_tless = (a_fts is not None) and (a_fts > 0.55 or (a_fts > 0.35 and (xg_a < 1.18 or a_l5_gf < 1.05)))
        if h_tless or a_tless:
            hi_fts = int(round(max(h_fts or 0.0, a_fts or 0.0) * 100))
            return f"KG Var: Gol atamama (kısır hücum) oranı %{hi_fts} ve düşük gol üretimi"

    elif pk == "over25":
        if poiss["over25"] < 0.60:
            return f"2.5 Üst: Model ihtimali {_fmt_below_pct(poiss['over25'], 60)} (< %60 eşiği)"
        if tot_xg < 2.85:
            return f"2.5 Üst: Toplam xG {tot_xg:.2f} (< 2.85 eşiği)"
        if (h_l5_gf + a_l5_gf) < 2.65:
            return f"2.5 Üst: Son 5 maç toplam gol üretimi düşük ({h_l5_gf + a_l5_gf:.2f} < 2.65)"

    elif pk == "over15":
        is_c_lg = lid in CONTROLLED_UNDER_LEAGUES
        min_p15 = 0.79 if is_c_lg else 0.75
        min_x15 = 2.80 if is_c_lg else 2.55
        min_g15 = 2.45 if is_c_lg else 2.25
        if poiss["over15"] < min_p15:
            return f"1.5 Üst: Model ihtimali {_fmt_below_pct(poiss['over15'], int(round(min_p15*100)))} (< %{int(round(min_p15*100))} eşiği)"
        if tot_xg < min_x15:
            return f"1.5 Üst: Toplam xG {tot_xg:.2f} (< {min_x15:.2f} eşiği)"
        if max(h_form, a_form) < 42:
            return "1.5 Üst: İki takımın da son 5 formu zayıf (< %42)"
        if (h_l5_gf + a_l5_gf) < min_g15:
            return f"1.5 Üst: Son 5 maç toplam gol üretimi düşük ({h_l5_gf + a_l5_gf:.2f} < {min_g15:.2f})"
        if (ctx.get("h_recent_draws", 0) >= 3 or ctx.get("a_recent_draws", 0) >= 3) and (poiss["msx"] >= 0.28 or tot_xg < 2.85):
            return "1.5 Üst: Beraberlik serisi ve 0-0 / kısır maç riski yüksek"
        if h_fts is not None and a_fts is not None and h_fts >= 0.32 and a_fts >= 0.32:
            return "1.5 Üst: İki takımın da gol atamama oranı yüksek (≥ %32)"
        if h_cs is not None and a_cs is not None and h_cs >= 0.40 and a_cs >= 0.40:
            return "1.5 Üst: İki takım da çok sık gol yemeden bitiriyor (≥ %40)"

    elif pk == "under35":
        if lid in HIGH_TEMPO_NO_UNDER_LEAGUES:
            return "3.5 Alt: Yüksek tempolu ligde Alt tercihi kapalı"
        if poiss["under35"] < 0.73 or tot_xg > 2.45:
            return f"3.5 Alt: Toplam gol beklentisi yüksek (xG {tot_xg:.2f})"
        if h_l5_tot > 3.20 or a_l5_tot > 3.20:
            return "3.5 Alt: Son 5 maç gol temposu patlama sınırının üstünde (> 3.20)"
        if h2h_over35 > 1:
            return "3.5 Alt: H2H geçmişinde 4+ gollü maç sayısı yüksek"
        if h_cs is not None and a_cs is not None and h_cs < 0.20 and a_cs < 0.20:
            return "3.5 Alt: İki takımın da savunma direnci düşük (gol yememe < %20)"

    elif pk == "under25":
        if lid not in UNDER25_CONTROLLED_TIER1_LEAGUES:
            return "2.5 Alt: Yalnızca kontrollü 1. liglere açık"
        if poiss["under25"] < 0.62 or tot_xg > UNDER25_MAX_XG:
            return f"2.5 Alt: Gol beklentisi dar sınırın üstünde (xG {tot_xg:.2f} > {UNDER25_MAX_XG:.2f})"
        if h_def < 48 or a_def < 48:
            return "2.5 Alt: Savunma direnci eşik altında (< %48)"
        if h_l5_tot > 2.55 or a_l5_tot > 2.55 or h2h_over35 > 0:
            return "2.5 Alt: Son 5 maç / H2H gol patlama riski var"

    elif pk == "dc1x":
        req_unb = TIER1_HOME_UNBEATEN_MIN if (lid in TR_EU_TIER1_LEAGUES) else TIER2_HOME_UNBEATEN_MIN
        h_unb_ok = (h_prof["played"] < 4) or (h_prof["unbeaten_rate"] is not None and h_prof["unbeaten_rate"] >= req_unb)
        if a_opp_hot:
            return f"1X: Deplasman son 5 maçta çok formda/yenilgisiz (%{int(round(a_form))})"
        if poiss["dc1x"] < 0.62:
            return f"1X: Model ihtimali {_fmt_below_pct(poiss['dc1x'], 62)} (< %62 eşiği)"
        if poiss["dc1x"] > 0.94:
            return "1X: Oran çok düşük (ölü oran bandı)"
        if h_form < 40:
            return f"1X: Ev sahibi son 5 maç formu zayıf (%{int(round(h_form))} < %40)"
        if h_losses > 2:
            return f"1X: Ev sahibi son 5 maçta {h_losses} yenilgi aldı"
        if not h_unb_ok:
            unb_pct = int(round((h_prof["unbeaten_rate"] or 0.0) * 100))
            return f"1X: Evinde kaybetmeme oranı %{unb_pct} (< %{int(round(req_unb*100))} eşiği)"

    elif pk == "dcx2":
        if lid in NO_AWAY_PICK_LEAGUES:
            return "X2: Konferans Ligi / alt lig deplasman yasağı"
        if h_opp_hot:
            return f"X2: Ev sahibi son 5 maçta çok formda/yenilgisiz (%{int(round(h_form))})"
        a_unb_ok = (a_prof["played"] < 4) or (a_prof["unbeaten_rate"] is not None and a_prof["unbeaten_rate"] >= 0.65)
        if poiss["dcx2"] < 0.66:
            return f"X2: Model ihtimali {_fmt_below_pct(poiss['dcx2'], 66)} (< %66 eşiği)"
        if a_form < 58 or a_form < (h_form + 5):
            return f"X2: Deplasman form üstünlüğü yetersiz (%{int(round(a_form))} vs %{int(round(h_form))})"
        if a_losses > 1:
            return f"X2: Deplasman son 5 maçta {a_losses} yenilgi aldı"
        if not a_unb_ok:
            unb_pct = int(round((a_prof["unbeaten_rate"] or 0.0) * 100))
            return f"X2: Dış sahada kaybetmeme oranı %{unb_pct} (< %65 eşiği)"

    elif pk == "ms1":
        h_win_ok = (h_prof["played"] < 4) or (
            h_prof["win_rate"] is not None and h_prof["win_rate"] >= 0.45
            and (a_prof["loss_rate"] is None or a_prof["loss_rate"] >= 0.30)
        )
        if poiss["ms1"] < 0.56:
            return f"MS 1: Model galibiyet ihtimali {_fmt_below_pct(poiss['ms1'], 56)} (< %56 eşiği)"
        if h_form < 55:
            return f"MS 1: Ev sahibi son 5 formu %{int(round(h_form))} (< %55 eşiği)"
        if h_losses > 1:
            return f"MS 1: Ev sahibi son 5 maçta {h_losses} yenilgi aldı"
        if not h_win_ok:
            return "MS 1: İç saha galibiyet / rakip yenilgi oranı eşik altında"

    elif pk == "ms2":
        if lid in NO_AWAY_PICK_LEAGUES:
            return "MS 2: Konferans Ligi / alt lig deplasman yasağı"
        huge_a_gap = (a_form >= 68 and (a_form - h_form) >= 35 and xg_a >= 1.85 and a_losses <= 1)
        a_win_ok = (a_prof["played"] < 4) or (
            (
                a_prof["win_rate"] is not None and a_prof["win_rate"] >= 0.50
                and (h_prof["loss_rate"] is None or h_prof["loss_rate"] >= 0.35)
            )
            or (
                huge_a_gap
                and (a_prof["win_rate"] is None or a_prof["win_rate"] >= 0.33)
                and (a_prof["unbeaten_rate"] is None or a_prof["unbeaten_rate"] >= 0.50)
                and (h_prof["loss_rate"] is None or h_prof["loss_rate"] >= 0.25)
            )
        )
        if poiss["ms2"] < 0.58:
            return f"MS 2: Model galibiyet ihtimali {_fmt_below_pct(poiss['ms2'], 58)} (< %58 eşiği)"
        if a_form < 62 or a_losses > 1:
            return f"MS 2: Deplasman son 5 formu eşik altında (%{int(round(a_form))})"
        if not a_win_ok:
            return "MS 2: Dış saha galibiyet / ev sahibi yenilgi oranı eşik altında"

    elif pk in ("home_over15", "ms1_over15", "ms1_over25"):
        if xg_h < 1.80 or h_l5_gf < 1.45 or h_form < 55 or h_losses > 1:
            return f"{lbl}: Ağır ev favorisi gol/form eşikleri sağlanmadı"
        if h_fts is not None and h_fts > 0.25:
            return f"{lbl}: Ev sahibi gol atamama oranı yüksek (> %25)"

    elif pk in ("away_over15", "ms2_over15", "ms2_over25"):
        if lid in NO_AWAY_PICK_LEAGUES:
            return f"{lbl}: Konferans Ligi / alt lig deplasman yasağı"
        if xg_a < 1.80 or a_l5_gf < 1.50 or a_form < 60 or a_losses > 1:
            return f"{lbl}: Ağır deplasman favorisi gol/form eşikleri sağlanmadı"

    elif pk in ("ms1_under35", "ms1_under45"):
        if lid in HIGH_TEMPO_NO_UNDER_LEAGUES:
            return f"{lbl}: Yüksek tempolu ligde Alt kombosu kapalı"
        max_xg_lim = 2.65 if pk == "ms1_under35" else 3.05
        if tot_xg > max_xg_lim or h_form < 55 or h_losses > 1:
            return f"{lbl}: Kontrollü ev favorisi gol/form eşikleri sağlanmadı"

    elif pk in ("ms2_under35", "ms2_under45"):
        if lid in NO_AWAY_PICK_LEAGUES:
            return f"{lbl}: Konferans Ligi / alt lig deplasman yasağı"
        if lid in HIGH_TEMPO_NO_UNDER_LEAGUES:
            return f"{lbl}: Yüksek tempolu ligde Alt kombosu kapalı"
        max_xg_lim = 2.65 if pk == "ms2_under35" else 3.05
        if tot_xg > max_xg_lim or a_form < 60 or a_losses > 1:
            return f"{lbl}: Kontrollü deplasman favorisi gol/form eşikleri sağlanmadı"

    # 2) On-istatistigi gectiyse resmi piyasa/oran/uzlasma asamasindaki elenme sebebini bul
    ang_like = {"pick": lbl, "pick_key": pk, "prob": poiss.get(pk, 0.55)}
    return _diagnose_market_stage_for_angle(ang_like, lid, market_odds_dict, poiss)


def build_uefa_radar_entry(fixture, pred_payload, market_odds_dict, is_live_iddaa, reject_reason, congested_map=None, rest_map=None, standings_map=None, pre_intel=None, inj_counts=(0, 0)):
    """
    Resmi kupona giremeyen bir UEFA maci (CL / EL / ECL) icin 0 ekstra API kredisiyle
    tam istatistik + en makul egilim tavsiyesi + elenme gerekcesi uretir.
    """
    congested_map = congested_map or {}
    fx = fixture.get("fixture", {})
    lg = fixture.get("league", {})
    tm = fixture.get("teams", {})

    home_id = (tm.get("home") or {}).get("id")
    away_id = (tm.get("away") or {}).get("id")
    home_name = (tm.get("home") or {}).get("name", "Ev Sahibi")
    away_name = (tm.get("away") or {}).get("name", "Deplasman")
    league_id = lg.get("id")
    league_name = lg.get("name", "UEFA")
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

    is_dom_cup_r = (league_id in MAJOR_DOMESTIC_CUPS) or is_european_domestic_cup(fixture)
    h_prof = extract_team_profile(h_league, "home")
    a_prof = extract_team_profile(a_league, "away")

    h_l5 = h_data.get("last_5", {}) or {}
    a_l5 = a_data.get("last_5", {}) or {}
    h_gf_raw_r = ((h_league.get("goals") or {}).get("for") or {}).get("average", {}).get("home")
    a_gf_raw_r = ((a_league.get("goals") or {}).get("for") or {}).get("average", {}).get("away")
    h_ga_raw_r = ((h_league.get("goals") or {}).get("against") or {}).get("average", {}).get("home")
    a_ga_raw_r = ((a_league.get("goals") or {}).get("against") or {}).get("average", {}).get("away")

    h_l5_gf = safe_float(((h_l5.get("goals") or {}).get("for") or {}).get("average"), safe_float(h_gf_raw_r, 1.35))
    h_l5_ga = safe_float(((h_l5.get("goals") or {}).get("against") or {}).get("average"), safe_float(h_ga_raw_r, 1.15))
    a_l5_gf = safe_float(((a_l5.get("goals") or {}).get("for") or {}).get("average"), safe_float(a_gf_raw_r, 1.15))
    a_l5_ga = safe_float(((a_l5.get("goals") or {}).get("against") or {}).get("average"), safe_float(a_ga_raw_r, 1.35))

    h_use_l5_r = (h_prof["played_side"] < 2)
    a_use_l5_r = (a_prof["played_side"] < 2)
    h_gf_home = h_l5_gf if (h_use_l5_r or h_gf_raw_r is None) else safe_float(h_gf_raw_r, 1.35)
    h_ga_home = h_l5_ga if (h_use_l5_r or h_ga_raw_r is None) else safe_float(h_ga_raw_r, 1.15)
    a_gf_away = a_l5_gf if (a_use_l5_r or a_gf_raw_r is None) else safe_float(a_gf_raw_r, 1.15)
    a_ga_away = a_l5_ga if (a_use_l5_r or a_ga_raw_r is None) else safe_float(a_ga_raw_r, 1.35)

    h_form_pct = safe_float(h_l5.get("form"), 50.0)
    a_form_pct = safe_float(a_l5.get("form"), 50.0)
    h_att_pct = safe_float(h_l5.get("att"), 50.0)
    a_att_pct = safe_float(a_l5.get("att"), 50.0)
    h_def_pct = safe_float(h_l5.get("def"), 50.0)
    a_def_pct = safe_float(a_l5.get("def"), 50.0)

    home_form_arr = translate_form(h_league.get("form"))
    away_form_arr = translate_form(a_league.get("form"))

    w_season_r = 0.25 if (is_dom_cup_r or h_prof["played"] < 3 or a_prof["played"] < 3) else 0.60
    w_last5_r = 1.0 - w_season_r
    raw_xg_h_r = (w_season_r * ((h_gf_home + a_ga_away) / 2.0) + w_last5_r * ((h_l5_gf + a_l5_ga) / 2.0)) * 1.06
    raw_xg_a_r = (w_season_r * ((a_gf_away + h_ga_home) / 2.0) + w_last5_r * ((a_l5_gf + h_l5_ga) / 2.0)) * 0.95
    form_edge = max(-0.07, min(0.07, (h_form_pct - a_form_pct) / 650.0))
    raw_xg_h_r = max(0.28, raw_xg_h_r * (1.0 + form_edge))
    raw_xg_a_r = max(0.24, raw_xg_a_r * (1.0 - form_edge))

    rest_map = rest_map or {}
    standings_map = standings_map or {}
    r_h_entry = rest_map.get(home_id)
    r_a_entry = rest_map.get(away_id)
    r_h_rest = _rest_days_val(r_h_entry)
    r_a_rest = _rest_days_val(r_a_entry)
    r_h_st = standings_map.get((league_id, home_id)) or {}
    r_a_st = standings_map.get((league_id, away_id)) or {}
    r_standings_note = (
        f"Ev {r_h_st['label']} vs Dep {r_a_st['label']}"
        if (r_h_st.get("label") and r_a_st.get("label")) else None
    )
    r_rest_note = _format_rest_note(r_h_entry, r_a_entry)

    rh_ic, ra_ic = (inj_counts if isinstance(inj_counts, (tuple, list)) and len(inj_counts) == 2 else (0, 0))
    xg_home, xg_away = compute_calibrated_lambdas(
        raw_xg_h_r, raw_xg_a_r, league_id, is_dom_cup_r, h_prof, a_prof,
        market_odds_dict=market_odds_dict,
        h_inj_cnt=rh_ic, a_inj_cnt=ra_ic,
        h_rest_days=r_h_rest, a_rest_days=r_a_rest,
        h_motiv=r_h_st.get("motivation"), a_motiv=r_a_st.get("motivation"),
        h_travel_tired=_rest_is_away_trip(r_h_entry), a_travel_tired=_rest_is_away_trip(r_a_entry),
        intel_adj=pre_intel,
    )
    total_xg = xg_home + xg_away

    r_sim_seed = int(fx.get("id") or 0) * 31 + int(kickoff_ts or 0) % 997
    poiss, r_top5_scores = simulate_match_monte_carlo(
        xg_home, xg_away, seed=r_sim_seed, league_id=league_id,
        h_cs=h_prof.get("cs_rate"), a_cs=a_prof.get("cs_rate"), n_sims=SIM_RUNS
    )

    api_p_h = safe_float((preds.get("percent") or {}).get("home"), poiss["ms1"] * 100) / 100.0
    api_p_d = safe_float((preds.get("percent") or {}).get("draw"), poiss["msx"] * 100) / 100.0
    api_p_a = safe_float((preds.get("percent") or {}).get("away"), poiss["ms2"] * 100) / 100.0
    if api_p_h + api_p_d + api_p_a > 0.5:
        blended_h = 0.70 * poiss["ms1"] + 0.30 * api_p_h
        blended_d = 0.70 * poiss["msx"] + 0.30 * api_p_d
        blended_a = 0.70 * poiss["ms2"] + 0.30 * api_p_a
        norm = blended_h + blended_d + blended_a
        raw_h = max(0.05, poiss["ms1"])
        raw_a = max(0.05, poiss["ms2"])
        poiss["ms1"] = blended_h / norm
        poiss["msx"] = blended_d / norm
        poiss["ms2"] = blended_a / norm
        poiss["dc1x"] = poiss["ms1"] + poiss["msx"]
        poiss["dcx2"] = poiss["ms2"] + poiss["msx"]
        poiss["ms1_over15"] = min(poiss["ms1"] * 0.94, poiss["ms1_over15"] * (poiss["ms1"] / raw_h))
        poiss["ms2_over15"] = min(poiss["ms2"] * 0.94, poiss["ms2_over15"] * (poiss["ms2"] / raw_a))
        poiss["ms1_over25"] = min(poiss["ms1"] * 0.85, poiss["over25"] * 0.92, poiss["ms1_over25"] * (poiss["ms1"] / raw_h))
        poiss["ms2_over25"] = min(poiss["ms2"] * 0.85, poiss["over25"] * 0.92, poiss["ms2_over25"] * (poiss["ms2"] / raw_a))
        poiss["ms1_under35"] = min(poiss["ms1"] * 0.92, poiss["under35"] * 0.95, poiss["ms1_under35"] * (poiss["ms1"] / raw_h))
        poiss["ms2_under35"] = min(poiss["ms2"] * 0.92, poiss["under35"] * 0.95, poiss["ms2_under35"] * (poiss["ms2"] / raw_a))
        poiss["ms1_under45"] = min(poiss["ms1"] * 0.97, poiss["under45"] * 0.97, poiss["ms1_under45"] * (poiss["ms1"] / raw_h))
        poiss["ms2_under45"] = min(poiss["ms2"] * 0.97, poiss["under45"] * 0.97, poiss["ms2_under45"] * (poiss["ms2"] / raw_a))

    h2h_recent = h2h_list[:5]
    h2h_btts = h2h_over35 = h2h_total_goals = 0
    for m in h2h_recent:
        g = m.get("goals") or {}
        gh, ga = g.get("home"), g.get("away")
        if isinstance(gh, int) and isinstance(ga, int):
            h2h_total_goals += (gh + ga)
            if gh >= 1 and ga >= 1:
                h2h_btts += 1
            if gh + ga >= 4:
                h2h_over35 += 1
    h2h_count = len(h2h_recent)
    h2h_avg_goals = round(h2h_total_goals / h2h_count, 2) if h2h_count > 0 else None

    # Radar icin temel marketleri yasal piyasa agirligiyle (UEFA & Kupalar %68, Yerel Lig %55) yaristirip en mantikli 1 egilimi sec
    is_uefa_or_cup_r = (league_id in UEFA_COMPETITIONS) or is_dom_cup_r
    r_mkt_w = UEFA_MARKET_WEIGHT if is_uefa_or_cup_r else 0.55
    allow_away = (league_id not in NO_AWAY_PICK_LEAGUES)
    allow_under = (league_id not in HIGH_TEMPO_NO_UNDER_LEAGUES) and (not is_dom_cup_r)

    candidate_defs = [
        ("over15", "1.5 Üst", poiss["over15"]),
        ("over25", "2.5 Üst", poiss["over25"]),
        ("btts_yes", "KG Var", poiss["btts_yes"]),
        ("dc1x", "1X Çifte Şans", poiss["dc1x"]),
        ("ms1", "MS 1", poiss["ms1"]),
        ("home_over15", "Ev 1.5 Üst", poiss["home_over15"]),
        ("ms1_over15", "MS 1 & 1.5 Üst", poiss["ms1_over15"]),
        ("ms1_over25", "MS 1 & 2.5 Üst", poiss["ms1_over25"]),
    ]
    if allow_under:
        candidate_defs.extend([
            ("under35", "3.5 Alt", poiss["under35"]),
            ("under25", "2.5 Alt", poiss["under25"]),
            ("ms1_under45", "MS 1 & 4.5 Alt", poiss["ms1_under45"]),
            ("ms1_under35", "MS 1 & 3.5 Alt", poiss["ms1_under35"]),
        ])
    if allow_away:
        candidate_defs.extend([
            ("dcx2", "X2 Çifte Şans", poiss["dcx2"]),
            ("ms2", "MS 2", poiss["ms2"]),
            ("away_over15", "Dep 1.5 Üst", poiss["away_over15"]),
            ("ms2_over15", "MS 2 & 1.5 Üst", poiss["ms2_over15"]),
            ("ms2_over25", "MS 2 & 2.5 Üst", poiss["ms2_over25"]),
        ])
        if allow_under:
            candidate_defs.extend([
                ("ms2_under45", "MS 2 & 4.5 Alt", poiss["ms2_under45"]),
                ("ms2_under35", "MS 2 & 3.5 Alt", poiss["ms2_under35"]),
            ])

    o_ms1 = market_odds_dict.get("ms1") if market_odds_dict else None
    o_msx = market_odds_dict.get("msx") if market_odds_dict else None
    o_ms2 = market_odds_dict.get("ms2") if market_odds_dict else None
    has_full_1x2 = (o_ms1 is not None and o_msx is not None and o_ms2 is not None)
    # v11.5 YEREL KUPA AMATOR MAC KORUMASI: Canli 1-X-2 orani acilmamis kupa maclarini (or. Castanet-Marseille, Sable-Rennes) Radardan cikar!
    if is_dom_cup_r and (not market_odds_dict or not has_full_1x2):
        return None
    h_rec_losses = home_form_arr.count("M")
    a_rec_losses = away_form_arr.count("M")
    h_rec_draws = home_form_arr.count("B")
    a_rec_draws = away_form_arr.count("B")
    h_l5_tot_r = h_l5_gf + h_l5_ga
    a_l5_tot_r = a_l5_gf + a_l5_ga
    h_cs_r = h_prof.get("cs_rate")
    a_cs_r = a_prof.get("cs_rate")
    h_fts_r = h_prof.get("fts_rate")
    a_fts_r = a_prof.get("fts_rate")
    is_ctrl_lg_r = league_id in CONTROLLED_UNDER_LEAGUES
    h_opp_hot_r = (h_form_pct >= 65) or (len(home_form_arr) >= 4 and h_rec_losses == 0 and h_form_pct >= 58)
    a_opp_hot_r = (a_form_pct >= 65) or (len(away_form_arr) >= 4 and a_rec_losses == 0 and a_form_pct >= 58)

    # Canli 2.5 Alt/Ust piyasasi varsa, bultende direkt acilmayan 3.5 Alt / 1.5 Ust icin piyasa gol temposunu (lam_mkt) cikar
    lam_mkt_radar = None
    if market_odds_dict:
        if market_odds_dict.get("over25") and market_odds_dict.get("under25"):
            inv_o = 1.0 / market_odds_dict["over25"]
            inv_u = 1.0 / market_odds_dict["under25"]
            p_o25_m = max(0.08, min(0.92, inv_o / (inv_o + inv_u)))
            lam_mkt_radar = _solve_lambda_from_prob(p_o25_m, is_over=True, k_line=3)
        elif market_odds_dict.get("over25"):
            p_o25_m = max(0.10, min(0.90, IDDAA_PAYOUT_FOR_IMPLIED / market_odds_dict["over25"]))
            lam_mkt_radar = _solve_lambda_from_prob(p_o25_m, is_over=True, k_line=3)
        elif market_odds_dict.get("under25"):
            p_u25_m = max(0.10, min(0.90, IDDAA_PAYOUT_FOR_IMPLIED / market_odds_dict["under25"]))
            lam_mkt_radar = _solve_lambda_from_prob(p_u25_m, is_over=False, k_line=2)

    # v8.15 RADAR CANLI PIYASA ONCELIGI:
    # Mac yasal bultenle eslestiyse ve en az 1 oynanabilir canli piyasa marketi (>=1.14) varsa,
    # bultende olmayan hayali Model secenegine (or. 1.5 Ust @1.07) ASLA dusme!
    best_live_lean = None
    best_model_lean = None

    for pk, label, m_prob in candidate_defs:
        # Kilit 2 (Radar): Ana Mac Sonucu (1-X-2) bultende acik degilse 1X/X2 tamamen KAPALI!
        if pk in ("dc1x", "dcx2") and not has_full_1x2:
            continue
        if pk in ("ms1", "ms2") and market_odds_dict and not has_full_1x2:
            continue

        # v8.15 RADAR FORM & MODEL KILIDI (Kotu formlu takim + formda/yenilgisiz rakibe karsi cifte sans yasagi!)
        if pk == "dc1x":
            if m_prob < 0.58 or poiss["ms2"] >= 0.42 or h_form_pct < 35 or h_rec_losses >= 3 or a_opp_hot_r:
                continue
        elif pk == "dcx2":
            if m_prob < 0.60 or poiss["ms1"] >= 0.42 or a_form_pct < 40 or a_rec_losses >= 3 or h_opp_hot_r:
                continue
        elif pk == "ms1":
            if m_prob < 0.48 or h_form_pct < 45 or h_rec_losses >= 3:
                continue
        elif pk == "ms2":
            if m_prob < 0.50 or a_form_pct < 50 or a_rec_losses >= 3:
                continue
        elif pk == "under35":
            if (
                m_prob < 0.72
                or total_xg > 2.45
                or h_l5_tot_r > 3.20
                or a_l5_tot_r > 3.20
                or h2h_over35 > 1
                or (h_cs_r is not None and a_cs_r is not None and h_cs_r < 0.20 and a_cs_r < 0.20)
            ):
                continue
        elif pk == "under25":
            if (
                league_id not in UNDER25_CONTROLLED_TIER1_LEAGUES
                or m_prob < 0.60
                or total_xg > UNDER25_MAX_XG
                or h_l5_tot_r > 2.65
                or a_l5_tot_r > 2.65
                or h2h_over35 > 0
            ):
                continue
        elif pk == "over15":
            r_o15_p = 0.78 if is_ctrl_lg_r else 0.74
            r_o15_xg = 2.75 if is_ctrl_lg_r else 2.55
            r_draw_trap = (h_rec_draws >= 3 or a_rec_draws >= 3) and (poiss["msx"] >= 0.28 or total_xg < 2.85)
            if (
                m_prob < r_o15_p
                or total_xg < r_o15_xg
                or (h_l5_gf + a_l5_gf) < 2.20
                or r_draw_trap
                or (h_fts_r is not None and a_fts_r is not None and h_fts_r >= 0.32 and a_fts_r >= 0.32)
            ):
                continue
        elif pk == "over25" and (m_prob < 0.58 or total_xg < 2.80):
            continue
        elif pk == "btts_yes":
            # v11.5 RADAR KG VAR KALITE KILIDI: Form cokusu (<%34) veya kisir hucum (FTS >%38) yasak!
            if (
                m_prob < 0.54
                or xg_home < 1.05
                or xg_away < 0.95
                or total_xg < 2.42
                or h_l5_gf < 0.90
                or a_l5_gf < 0.85
                or h_form_pct < 34
                or a_form_pct < 34
                or (h_cs_r is not None and h_cs_r > 0.42)
                or (a_cs_r is not None and a_cs_r > 0.42)
                or (h_fts_r is not None and h_fts_r > 0.38)
                or (a_fts_r is not None and a_fts_r > 0.38)
            ):
                continue
        elif pk in ("ms1_over25", "ms2_over25") and m_prob < 0.45:
            continue
        elif pk == "ms1_under35" and (m_prob < 0.46 or total_xg > 2.75 or h_form_pct < 45 or h_rec_losses >= 3):
            continue
        elif pk == "ms2_under35" and (m_prob < 0.46 or total_xg > 2.75 or a_form_pct < 50 or a_rec_losses >= 3):
            continue
        elif pk == "ms1_under45" and (m_prob < 0.52 or total_xg > 3.15 or h_form_pct < 45 or h_rec_losses >= 3):
            continue
        elif pk == "ms2_under45" and (m_prob < 0.52 or total_xg > 3.15 or a_form_pct < 50 or a_rec_losses >= 3):
            continue

        # Piyasa cok acik sekilde karsiysa sacma deplasman/ev secimini ele
        if pk in ("dcx2", "ms2") and o_ms1 is not None and o_ms2 is not None and o_ms2 > o_ms1 + 0.15:
            continue
        if pk == "ms1" and o_ms1 is not None and o_ms2 is not None and o_ms1 > o_ms2 + 0.15:
            continue
        if pk == "dc1x" and o_ms1 is not None and o_ms1 > HOME_DC_MAX_MS1_ODD:
            continue

        # OLU CIFTE SANS YASAGI: Favori takim zaten @1.48 veya altindaysa 1X/X2 (~1.02-1.10) yerine direkt MS 1/2 veya gol sec!
        if pk == "dc1x" and o_ms1 is not None and o_ms1 <= 1.48:
            continue
        if pk == "dcx2" and o_ms2 is not None and o_ms2 <= 1.48:
            continue

        real_odd = market_odds_dict.get(pk) if market_odds_dict else None
        is_prom = pk in ("home_over15", "away_over15", "ms1_over15", "ms2_over15", "ms1_over25", "ms2_over25", "ms1_under35", "ms2_under35", "ms1_under45", "ms2_under45")

        if real_odd is not None:
            odd = real_odd
            src = "piyasa"
            mkt_p = min(0.95, IDDAA_PAYOUT_FOR_IMPLIED / odd)
            if abs(mkt_p - m_prob) > (0.22 if pk == "under25" else 0.18):
                continue
            cons = (r_mkt_w * mkt_p) + ((1.0 - r_mkt_w) * m_prob)
            gap_pen = abs(m_prob - mkt_p) * 35.0
            live_b = 4.0
        elif is_prom:
            # Yasal bultende dogrudan orani olmayan kombine/takim marketi icin sentetik Model orani uretme
            continue
        elif pk in ("under35", "over15") and lam_mkt_radar is not None:
            mkt_p_anc = _poisson_cdf_total(lam_mkt_radar, 3) if pk == "under35" else (1.0 - _poisson_cdf_total(lam_mkt_radar, 1))
            cons = (r_mkt_w * mkt_p_anc) + ((1.0 - r_mkt_w) * m_prob)
            odd = estimate_fair_odd(cons)
            src = "model"
            gap_pen = abs(m_prob - mkt_p_anc) * 30.0
            live_b = 0.5
        else:
            odd = estimate_fair_odd(m_prob)
            src = "model"
            cons = m_prob * 0.96
            gap_pen = 3.0
            live_b = -2.0

        # v11.5 RADAR ORAN TABANI (2.5 Alt icin >=1.55, diger tum marketler icin >=1.20)
        if odd < (UNDER25_MIN_ODDS if pk == "under25" else RADAR_MIN_ODDS):
            continue
        # Kilit 3 (Radar): Model %90+ iken piyasa @1.20+ veriyorsa yanlis market sizintisi sayip reddet!
        if pk in ("dc1x", "dcx2") and m_prob >= 0.90 and odd >= 1.20:
            continue

        # Oran tatli bolge bonusu
        if 1.20 <= odd <= 1.75:
            odd_b = 5.5
        elif odd < 1.20:
            odd_b = 0.5
        elif odd <= 2.15:
            odd_b = 1.5
        else:
            odd_b = -8.0

        # Net favori direkt galibiyet / kombine bonusu
        win_fav_b = 0.0
        if pk == "ms1" and src == "piyasa" and 1.18 <= odd <= 1.68 and m_prob >= 0.56:
            win_fav_b = 6.5
        elif pk == "ms2" and src == "piyasa" and 1.18 <= odd <= 1.68 and m_prob >= 0.56:
            win_fav_b = 5.5
        elif pk in ("ms1_over25", "ms2_over25") and src == "piyasa" and 1.25 <= odd <= 1.95:
            win_fav_b = 8.5
        elif pk in ("ms1_under35", "ms2_under35") and src == "piyasa" and 1.25 <= odd <= 1.90:
            win_fav_b = 8.0
        elif pk in ("ms1_under45", "ms2_under45") and src == "piyasa" and 1.20 <= odd <= 1.72:
            win_fav_b = 7.5

        btts_b = 6.5 if (pk == "btts_yes" and src == "piyasa" and cons >= 0.54 and odd <= 1.75) else 0.0
        o25_b = 5.0 if (pk == "over25" and src == "piyasa" and cons >= 0.57 and 1.25 <= odd <= 1.75) else 0.0
        u35_b = 2.0 if (pk == "under35" and total_xg <= 2.25 and cons >= 0.74 and 1.22 <= odd <= 1.48) else 0.0
        r_mh5, _, r_mh3 = compute_modal_support(pk, r_top5_scores)
        r_modal_b = 3.0 if r_mh5 >= 4 else (1.5 if r_mh5 == 3 else (-3.0 if (pk == "over25" and r_mh5 <= 1) else 0.0))
        sc_val = (cons * 100.0) + live_b + odd_b + win_fav_b + btts_b + o25_b + u35_b + r_modal_b - gap_pen

        lean_obj = {
            "pick": label,
            "pick_key": pk,
            "odds": odd,
            "odds_source": src,
            "confidence": int(round(min(88, max(50, cons * 100.0)))),
            "score": round(sc_val, 2),
        }
        if src == "piyasa":
            if best_live_lean is None or sc_val > best_live_lean["score"]:
                best_live_lean = lean_obj
        else:
            if best_model_lean is None or sc_val > best_model_lean["score"]:
                best_model_lean = lean_obj

    # Yerel kupalarda canli piyasa secimi cikmadiysa sentetik Model uretme, maci Radardan cikar
    if is_dom_cup_r and best_live_lean is None:
        return None

    best_lean = best_live_lean if best_live_lean is not None else best_model_lean

    if best_lean is None:
        # v11.5 RADAR MINIMUM KALITE TABANI (Zorla Cop Mac Doldurma Yasagi!):
        # Dar gunlerde 15'e tamamlamak ugruna %48 ihtimalli 2.5 Ust veya %45 kisir hucumlu KG Var uretilmez!
        if is_dom_cup_r:
            return None
        h2h_high_goals = (h2h_count >= 3 and h2h_avg_goals is not None and h2h_avg_goals >= 3.40)
        grace_u35_ok = (
            allow_under
            and total_xg <= 2.55
            and not h2h_high_goals
            and h_l5_tot_r <= 3.30
            and a_l5_tot_r <= 3.30
            and h2h_over35 <= 1
        )
        grace_u25_ok = (
            allow_under
            and league_id in UNDER25_CONTROLLED_TIER1_LEAGUES
            and total_xg <= UNDER25_MAX_XG
            and not h2h_high_goals
            and h_l5_tot_r <= 2.65
            and a_l5_tot_r <= 2.65
            and h2h_over35 == 0
        )
        grace_cands = []
        for g_pk, g_lbl, g_prob in (
            ("dc1x", "1X Çifte Şans", poiss["dc1x"]),
            ("ms1", "MS 1", poiss["ms1"]),
            ("over15", "1.5 Üst", poiss["over15"]),
            ("under35", "3.5 Alt", poiss["under35"]),
            ("btts_yes", "KG Var", poiss["btts_yes"]),
            ("over25", "2.5 Üst", poiss["over25"]),
            ("under25", "2.5 Alt", poiss["under25"]),
            ("dcx2", "X2 Çifte Şans", poiss["dcx2"]),
            ("ms2", "MS 2", poiss["ms2"]),
        ):
            if g_pk in ("dcx2", "ms2") and not allow_away:
                continue
            if g_pk == "under35" and (not grace_u35_ok or g_prob < 0.70):
                continue
            if g_pk == "under25" and (not grace_u25_ok or g_prob < 0.60):
                continue
            if g_pk == "over15" and (g_prob < 0.73 or total_xg < 2.50):
                continue
            if g_pk == "over25" and (g_prob < 0.55 or total_xg < 2.70):
                continue
            if g_pk in ("ms1", "ms2") and g_prob < 0.54:
                continue
            if g_pk in ("dc1x", "dcx2") and (not has_full_1x2 or g_prob < 0.60):
                continue
            if g_pk in ("dcx2", "ms2") and o_ms1 is not None and o_ms2 is not None and o_ms2 > o_ms1 + 0.15:
                continue
            if g_pk == "ms1" and o_ms1 is not None and o_ms2 is not None and o_ms1 > o_ms2 + 0.15:
                continue
            if g_pk == "dc1x" and (h_form_pct < 35 or h_rec_losses >= 3 or a_opp_hot_r or (o_ms1 is not None and (o_ms1 <= 1.48 or o_ms1 > HOME_DC_MAX_MS1_ODD))):
                continue
            if g_pk == "dcx2" and (a_form_pct < 35 or a_rec_losses >= 3 or h_opp_hot_r or (o_ms2 is not None and o_ms2 <= 1.48)):
                continue
            if g_pk == "btts_yes" and (
                g_prob < 0.54
                or min(h_form_pct, a_form_pct) < 34
                or (h_fts_r is not None and h_fts_r > 0.38)
                or (a_fts_r is not None and a_fts_r > 0.38)
            ):
                continue
            g_mh5, _, _ = compute_modal_support(g_pk, r_top5_scores)
            real_g = (market_odds_dict or {}).get(g_pk)
            min_req_odd = UNDER25_MIN_ODDS if g_pk == "under25" else RADAR_MIN_ODDS
            if real_g is not None and real_g >= min_req_odd:
                mkt_p_g = min(0.95, IDDAA_PAYOUT_FOR_IMPLIED / real_g)
                if g_pk in ("ms1", "ms2") and (mkt_p_g - g_prob) > MAX_MARKET_FAV_OVERHYPE:
                    continue
                cons_g = (r_mkt_w * mkt_p_g) + ((1.0 - r_mkt_w) * g_prob)
                if cons_g >= 0.54 and abs(mkt_p_g - g_prob) <= (0.22 if g_pk == "under25" else 0.18):
                    grace_cands.append((cons_g * 100.0 + g_mh5 * 1.5, g_pk, g_lbl, real_g, "piyasa", cons_g))
        if grace_cands:
            grace_cands.sort(key=lambda x: x[0], reverse=True)
            _, g_pk, g_lbl, g_odd, g_src, g_cons = grace_cands[0]
            best_lean = {
                "pick": g_lbl, "pick_key": g_pk,
                "odds": g_odd, "odds_source": g_src,
                "confidence": int(round(min(84, max(54, g_cons * 100.0)))),
                "score": 48.0,
            }
        else:
            # Kalite tabanini gecen tek bir canli secim bile yoksa Radara cop mac ekleme!
            return None

    metrics = {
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
        "odd_under35": market_odds_dict.get("under35") if market_odds_dict else None,
        "h2h_avg_goals": h2h_avg_goals,
        "h2h_count": h2h_count,
        "h2h_btts": h2h_btts,
        "home_goals_avg": round(h_gf_home, 2),
        "away_goals_avg": round(a_gf_away, 2),
        "home_cs_pct": int(round(h_prof["cs_rate"] * 100)) if h_prof["cs_rate"] is not None else None,
        "away_cs_pct": int(round(a_prof["cs_rate"] * 100)) if a_prof["cs_rate"] is not None else None,
        "home_unbeaten_pct": int(round(h_prof["unbeaten_rate"] * 100)) if h_prof["unbeaten_rate"] is not None else None,
        "away_unbeaten_pct": int(round(a_prof["unbeaten_rate"] * 100)) if a_prof["unbeaten_rate"] is not None else None,
        "rotation_note": None,
        "rest_note": r_rest_note,
        "standings_note": r_standings_note,
        "context_note": (pre_intel.get("intel_brief") or pre_intel.get("scout_intel")) if isinstance(pre_intel, dict) else None,
        "tactical_matchup": pre_intel.get("tactical_matchup") if isinstance(pre_intel, dict) else None,
        "scout_intel": pre_intel.get("scout_intel") if isinstance(pre_intel, dict) else None,
        "news_count": int(pre_intel.get("news_count") or 0) if isinstance(pre_intel, dict) else 0,
        "pre_intel_applied": bool(pre_intel),
        "sim_runs": SIM_RUNS,
        "sim_top_scores": [f"{hg}-{ag} (%{int(round(p*100))})" for (hg, ag), p in r_top5_scores[:3]],
        "sim_modal_hits": compute_modal_support(best_lean["pick_key"], r_top5_scores)[0],
        "sim_prob_pick": int(round(poiss.get(best_lean["pick_key"], 0.55) * 100)),
    }

    radar_diag_ctx = {
        "league_id": league_id,
        "poiss": poiss,
        "xg_home": xg_home,
        "xg_away": xg_away,
        "total_xg": total_xg,
        "h_form_pct": h_form_pct,
        "a_form_pct": a_form_pct,
        "h_def_pct": h_def_pct,
        "a_def_pct": a_def_pct,
        "h_l5_gf": h_l5_gf,
        "h_l5_ga": h_l5_ga,
        "a_l5_gf": a_l5_gf,
        "a_l5_ga": a_l5_ga,
        "h_recent_losses": home_form_arr.count("M"),
        "a_recent_losses": away_form_arr.count("M"),
        "h_recent_draws": h_rec_draws,
        "a_recent_draws": a_rec_draws,
        "h_form_len": len(home_form_arr),
        "a_form_len": len(away_form_arr),
        "h_prof": h_prof,
        "a_prof": a_prof,
        "h2h_over35": h2h_over35,
    }
    matched_reason = diagnose_radar_pick_rejection(best_lean, radar_diag_ctx, market_odds_dict, reject_reason)

    item = {
        "fixture_id": fx.get("id"),
        "league_id": league_id,
        "league": f"{league_name}" + (f" ({country})" if country and country != "World" else ""),
        "kickoff": kickoff_time,
        "kickoff_ts": kickoff_ts,
        "home": home_name,
        "away": away_name,
        "coupon_type": "radar",
        "status": "radar_only",
        "status_label": "📡 RADAR TAVSİYESİ",
        "filter_reason": matched_reason or "Sıkı kupon kriterlerinin dışında kaldı",
        "pick": best_lean["pick"],
        "pick_key": best_lean["pick_key"],
        "confidence": best_lean["confidence"],
        "risk": "Test Radarı",
        "odds": best_lean["odds"],
        "odds_source": best_lean["odds_source"],
        "score_rank": best_lean["score"],
        "metrics": metrics,
        "injuries": [],
        "analysis": "",
    }
    item["_radar_diag_ctx"] = radar_diag_ctx
    item["_r_top5_scores"] = r_top5_scores
    item["analysis"] = build_rule_based_turkish_analysis(item)
    return item


def apply_preselection_injury_filter(pick_obj, inj_resp):
    """
    Secim ONCESI aktif sakatlik filtresi:
    - Takim bazli eksik sayisini sayar.
    - Destekledigimiz takimda 7+ eksik varsa maci eler (False dondurur).
    - 5-6 eksik varsa puan kirar ve Saglam 1'den cikarir (ban_safe1 = True).
    - Rakip takimda 4+ eksik varsa hafif avantaj puani ekler.
    """
    pick_obj["injury_checked"] = True
    if not inj_resp or not isinstance(inj_resp, list):
        return True

    hid = pick_obj.get("home_id")
    aid = pick_obj.get("away_id")
    home_players = set()
    away_players = set()
    seen = set()
    items = []

    for row in inj_resp:
        p_obj = row.get("player") or {}
        player = p_obj.get("name")
        ptype = str(p_obj.get("type") or "").strip().lower()
        reason = str(p_obj.get("reason") or "Eksik").strip()
        r_low = reason.lower()
        team_obj = row.get("team") or {}
        tid = team_obj.get("id")
        team_name = team_obj.get("name", "")
        if not player:
            continue
        # Supheli / belirsiz ('Questionable', 'Doubtful') oyunculari kesin eksik sayma!
        is_doubtful = ("questionable" in ptype or "doubtful" in ptype or "questionable" in r_low or "doubtful" in r_low)
        if not is_doubtful:
            if tid == hid:
                home_players.add(player)
            elif tid == aid:
                away_players.add(player)
            if player not in seen:
                seen.add(player)
                if len(items) < 4:
                    short_team = team_name.split(" ")[0] if team_name else ""
                    items.append(f"{player} ({short_team} - {reason})")

    pick_obj["injuries"] = items
    h_cnt = len(home_players)
    a_cnt = len(away_players)
    pk = pick_obj["pick_key"]

    # v11.5 SAKATLIK xG INDIRIMI + 5.000 YENIDEN SIMULASYON:
    # 3+ kesin eksik varsa o takimin hucum gucunu dusurup maci bastan 5.000 kez simule et!
    sctx = pick_obj.get("_sim_ctx")
    if sctx and (h_cnt >= 3 or a_cnt >= 3):
        new_lh, new_la = compute_calibrated_lambdas(
            sctx["raw_xg_home"], sctx["raw_xg_away"],
            sctx["league_id"], sctx["is_dom_cup"],
            sctx["h_prof"], sctx["a_prof"],
            market_odds_dict=pick_obj.get("_m_odds"),
            h_inj_cnt=h_cnt, a_inj_cnt=a_cnt,
            h_rest_days=sctx.get("h_rest_days"), a_rest_days=sctx.get("a_rest_days"),
            h_motiv=sctx.get("h_motiv"), a_motiv=sctx.get("a_motiv"),
            h_travel_tired=bool(sctx.get("h_travel_tired")), a_travel_tired=bool(sctx.get("a_travel_tired")),
            intel_adj=sctx.get("intel_adj"),
        )
        re_poiss, re_top5 = simulate_match_monte_carlo(
            new_lh, new_la, seed=sctx["sim_seed"] + 7,
            league_id=sctx["league_id"],
            h_cs=sctx["h_prof"].get("cs_rate"), a_cs=sctx["a_prof"].get("cs_rate"),
            n_sims=SIM_RUNS,
        )
        m_ref = pick_obj["metrics"]
        m_ref["xg_home"] = round(new_lh, 2)
        m_ref["xg_away"] = round(new_la, 2)
        m_ref["prob_ms1"] = int(round(re_poiss["ms1"] * 100))
        m_ref["prob_msx"] = int(round(re_poiss["msx"] * 100))
        m_ref["prob_ms2"] = int(round(re_poiss["ms2"] * 100))
        m_ref["prob_over15"] = int(round(re_poiss["over15"] * 100))
        m_ref["prob_over25"] = int(round(re_poiss["over25"] * 100))
        m_ref["prob_under25"] = int(round(re_poiss["under25"] * 100))
        m_ref["prob_under35"] = int(round(re_poiss["under35"] * 100))
        m_ref["prob_btts"] = int(round(re_poiss["btts_yes"] * 100))
        m_ref["prob_btts_no"] = int(round(re_poiss["btts_no"] * 100))
        m_ref["sim_top_scores"] = [f"{hg}-{ag} (%{int(round(p*100))})" for (hg, ag), p in re_top5[:3]]
        re_mh5, _, _ = compute_modal_support(pk, re_top5)
        m_ref["sim_modal_hits"] = re_mh5
        new_p = re_poiss.get(pk, 0.55)
        old_p = (m_ref.get("sim_prob_pick") or int(round(new_p * 100))) / 100.0
        m_ref["sim_prob_pick"] = int(round(new_p * 100))
        delta_p = (new_p - old_p) * 100.0
        if delta_p < -1.0:
            pick_obj["score_rank"] = round(pick_obj["score_rank"] + delta_p * 0.7, 2)
        # Sakatlik sonrasi 2.5 Ust ilk 5 skorda 2'nin altina veya %57 altina duserse Saglam 1'den cikar!
        if pk == "over25" and (re_mh5 < 2 or new_p < 0.57):
            pick_obj["ban_safe1"] = True
            pick_obj["score_rank"] = round(pick_obj["score_rank"] - 4.0, 2)
            print(f"[SAKATLIK RE-SIM] {pick_obj['home']} - {pick_obj['away']} ({pick_obj['pick']}): {h_cnt}/{a_cnt} eksik sonrasi sim %{int(round(new_p*100))} (ilk5:{re_mh5}) -> S1 disi.")

    # v8.17 AKILLI SAKATLIK FILTRESI: Canli piyasa orani bu eksikleri zaten fiyatladigi icin maci
    # koru korune silmek yerine puan kirip SAĞLAM 1'den SAĞLAM 2'ye kaydir (or. Juventus-Monza @1.23 korunur!)
    if pk in ("ms1", "dc1x", "home_over15", "ms1_over15", "ms1_over25", "ms1_under35", "ms1_under45"):
        if h_cnt >= 7:
            print(f"[SAKATLIK UYARI] {pick_obj['home']} - {pick_obj['away']} ({pick_obj['pick']}): Ev sahibinde {h_cnt} kesin eksik -> puan kirildi, S1 disi.")
            pick_obj["score_rank"] = round(pick_obj["score_rank"] - 8.5, 2)
            pick_obj["ban_safe1"] = True
        elif h_cnt >= 5:
            pick_obj["score_rank"] = round(pick_obj["score_rank"] - 5.0, 2)
            pick_obj["ban_safe1"] = True
        elif a_cnt >= 4:
            pick_obj["score_rank"] = round(pick_obj["score_rank"] + 2.0, 2)
    elif pk in ("ms2", "dcx2", "away_over15", "ms2_over15", "ms2_over25", "ms2_under35", "ms2_under45"):
        if a_cnt >= 7:
            print(f"[SAKATLIK UYARI] {pick_obj['home']} - {pick_obj['away']} ({pick_obj['pick']}): Deplasmanda {a_cnt} kesin eksik -> puan kirildi, S1 disi.")
            pick_obj["score_rank"] = round(pick_obj["score_rank"] - 8.5, 2)
            pick_obj["ban_safe1"] = True
        elif a_cnt >= 5:
            pick_obj["score_rank"] = round(pick_obj["score_rank"] - 5.0, 2)
            pick_obj["ban_safe1"] = True
        elif h_cnt >= 4:
            pick_obj["score_rank"] = round(pick_obj["score_rank"] + 2.0, 2)
    elif pk in ("over15", "over25"):
        if (h_cnt + a_cnt) >= 9:
            pick_obj["score_rank"] = round(pick_obj["score_rank"] - 5.0, 2)
            pick_obj["ban_safe1"] = True
    elif pk == "btts_yes":
        if max(h_cnt, a_cnt) >= 7:
            pick_obj["score_rank"] = round(pick_obj["score_rank"] - 6.0, 2)
            pick_obj["ban_safe1"] = True
        elif max(h_cnt, a_cnt) >= 5 or (h_cnt + a_cnt) >= 9:
            pick_obj["score_rank"] = round(pick_obj["score_rank"] - 3.5, 2)
    elif pk in ("under35", "under25"):
        if max(h_cnt, a_cnt) >= 6:
            pick_obj["score_rank"] = round(pick_obj["score_rank"] - 4.5, 2)
            pick_obj["ban_safe1"] = True

    return True


def _kickoff_minutes(item):
    """Macin baslama zamanini karsilastirilabilir dakika degerine cevirir."""
    ts = item.get("kickoff_ts") or 0
    if ts and ts > 100000:
        return ts / 60.0
    ko = str(item.get("kickoff") or "")
    if ":" in ko:
        try:
            hh, mm = [int(x) for x in ko.split(":")[:2]]
            return float(hh * 60 + mm)
        except ValueError:
            pass
    return 0.0


def _time_spread_penalty(group):
    """
    Ayni kupondaki en erken ve en gec mac arasindaki bekleme suresine gore ceza hesaplar:
    - <= 60 dk (1 saat icinde): 0 ceza (ideal eszamanli kupon)
    - 61-120 dk: hafif ceza (en fazla 1.2)
    - 121-180 dk: orta ceza (en fazla 3.0)
    - > 180 dk (3+ saat bekleme): yuksek ceza (en fazla 7.0)
    """
    if len(group) <= 1:
        return 0.0
    mins = [_kickoff_minutes(p) for p in group]
    span = max(mins) - min(mins)
    if span <= 60.0:
        return 0.0
    if span <= 120.0:
        return (span - 60.0) * 0.02
    if span <= 180.0:
        return 1.2 + (span - 120.0) * 0.03
    return 3.0 + min(4.0, (span - 180.0) * 0.025)


def _format_time_window(picks):
    if not picks:
        return ""
    ordered = sorted(picks, key=_kickoff_minutes)
    t_first = ordered[0].get("kickoff") or ""
    t_last = ordered[-1].get("kickoff") or ""
    if not t_first or t_first == "--:--":
        return ""
    if len(ordered) == 1 or t_first == t_last:
        return f"🕒 {t_first}"
    return f"🕒 {t_first}–{t_last}"





_GEMINI_STATE = {
    "candidates": None,
    "active_model": None,
    "dead_models": set(),
    "search_supported": None,
    "succeeded": False,
    "web_grounded": False,
    "rss_news_matches": 0,
    "intel_count": 0,
}

_GEMINI_FALLBACK_MODELS = [
    "gemini-flash-latest",
    "gemini-3-flash-preview",
    "gemini-2.5-flash",
    "gemini-2.5-pro",
    "gemini-2.0-flash",
    "gemini-2.5-flash-lite",
    "gemini-2.0-flash-lite",
]

_GEMINI_BAD_MODEL_KW = (
    "embedding", "imagen", "veo", "tts", "audio", "live", "robotics",
    "computer-use", "aqa", "bison", "gecko", "vision", "image", "learnlm",
    "gemma", "customtools", "deep-research",
)

_PICK_KEY_TO_LABEL = {
    "ms1": "MS 1", "msx": "MS X", "ms2": "MS 2",
    "dc1x": "1X Çifte Şans", "dc12": "12 Çifte Şans", "dcx2": "X2 Çifte Şans",
    "btts_yes": "KG Var", "btts_no": "KG Yok",
    "over15": "1.5 Üst", "over25": "2.5 Üst", "under25": "2.5 Alt", "under35": "3.5 Alt",
    "home_over15": "Ev 1.5 Üst", "away_over15": "Dep 1.5 Üst",
    "ms1_over15": "MS 1 & 1.5 Üst", "ms2_over15": "MS 2 & 1.5 Üst",
    "ms1_over25": "MS 1 & 2.5 Üst", "ms2_over25": "MS 2 & 2.5 Üst",
    "ms1_under35": "MS 1 & 3.5 Alt", "ms2_under35": "MS 2 & 3.5 Alt",
    "ms1_under45": "MS 1 & 4.5 Alt", "ms2_under45": "MS 2 & 4.5 Alt",
}

_EDITOR_ALLOWED_PIVOT_KEYS = {
    "ms1", "ms2", "dc1x", "dcx2", "over15", "over25", "under25", "under35", "btts_yes",
    "ms1_over15", "ms2_over15", "ms1_over25", "ms2_over25",
    "ms1_under35", "ms2_under35", "ms1_under45", "ms2_under45",
}

_EDITOR_VERDICT_BADGE = {
    "approve": "Editör Onaylı",
    "approve_promoted": "Editör Seçimi",
    "pivot": "Daha Güvenli Tercih",
    "caution": "Temkinli",
    "veto": "Riskli (Kupon Dışı)",
}


def _is_fortress_home(home_name, home_unbeaten_pct=None):
    """
    Seyirci/stat baskisinin gercekten major faktor oldugu kale statli kulupleri ayirt eder.
    Yuksek ic saha yenilmezligi ayri olarak home_unbeaten_pct alaninda verilir; siradan
    statli takimlar (or. Damac) icin sahte 'yogun taraftar atmosferi' uydurulmasini onler.
    """
    if not home_name or is_reserve_team(home_name):
        return False
    norm_h = normalize_team_name(home_name)
    if not norm_h:
        return False
    if norm_h in FORTRESS_HOME_TEAMS:
        return True
    h_tokens = set(norm_h.split())
    for f_team in FORTRESS_HOME_TEAMS:
        f_tokens = f_team.split()
        if len(f_tokens) >= 2 and set(f_tokens).issubset(h_tokens):
            return True
    return False


def _rank_gemini_model(model_id):
    """
    v11.5 MODEL SIRALAMASI:
    Tam Flash (veya Pro) modelleri her zaman -lite modellerin onunde tutulur!
    Boylece editor analizi ve canli web istihbarati yuzeysel lite sablonuna dusmez.
    """
    m = model_id.lower()
    score = 0
    if m == "gemini-flash-latest":
        score += 110
    if "flash" in m:
        score += 75
    elif "pro" in m:
        score += 65
    if "lite" in m:
        score -= 45
    if "exp" in m:
        score -= 18
    if "preview" in m:
        score -= 4
    ver_m = re.search(r"gemini-(\d+(?:\.\d+)?)", m)
    if ver_m:
        try:
            score += int(float(ver_m.group(1)) * 18)
        except ValueError:
            pass
    return score


def _discover_gemini_models(gemini_key):
    """
    v11.5 OTOMATIK GEMINI MODEL KESFI (0 Kota Maliyeti):
    Kullanicinin API anahtarinda anlik aktif olan ve generateContent destekleyen
    tum modelleri /v1beta/models uzerinden listeler; tam Flash/Pro modellerini one alir
    ve 12 adaylik genis havuzda gemini-2.5-flash / gemini-3-flash-preview'in her zaman
    korunmasini saglar.
    """
    if _GEMINI_STATE["candidates"] is not None:
        return _GEMINI_STATE["candidates"]

    discovered = []
    try:
        r = requests.get(
            f"https://generativelanguage.googleapis.com/v1beta/models?key={gemini_key}&pageSize=100",
            timeout=15,
        )
        if r.status_code == 200:
            models = (r.json() or {}).get("models") or []
            for m in models:
                if not isinstance(m, dict):
                    continue
                methods = m.get("supportedGenerationMethods") or []
                if "generateContent" not in methods:
                    continue
                raw_name = str(m.get("name") or "").strip()
                mid = raw_name.split("/")[-1] if "/" in raw_name else raw_name
                low = mid.lower()
                if not low.startswith("gemini"):
                    continue
                if any(bad in low for bad in _GEMINI_BAD_MODEL_KW):
                    continue
                discovered.append(mid)
            discovered.sort(key=_rank_gemini_model, reverse=True)
            if discovered:
                print(f"[GEMINI KESIF] Anahtarda {len(discovered)} aktif model bulundu -> oncelik: {', '.join(discovered[:5])}")
    except Exception as e:
        print(f"[GEMINI KESIF] Model listesi alinamadi, yedek zincir kullanilacak: {str(e)[:90]}")

    ordered = []
    seen = set()
    for mid in discovered + _GEMINI_FALLBACK_MODELS:
        if mid and mid not in seen:
            seen.add(mid)
            ordered.append(mid)

    _GEMINI_STATE["candidates"] = ordered[:12]
    return _GEMINI_STATE["candidates"]


def _parse_json_lenient(text):
    """Web grounding ciktilarindaki markdown/aciklama sarmalayicilarinin icinden JSON dizi/nesnesini guvenle ayiklar."""
    t = str(text or "").strip()
    if t.startswith("```"):
        t = re.sub(r"^```(?:json)?\s*", "", t, flags=re.IGNORECASE)
        t = re.sub(r"\s*```$", "", t)
    t = t.strip()
    try:
        return json.loads(t)
    except Exception:
        pass
    l_idx = t.find("[")
    r_idx = t.rfind("]")
    if l_idx != -1 and r_idx > l_idx:
        return json.loads(t[l_idx:r_idx + 1])
    l_obj = t.find("{")
    r_obj = t.rfind("}")
    if l_obj != -1 and r_obj > l_obj:
        return json.loads(t[l_obj:r_obj + 1])
    raise ValueError("JSON dizisi ayiklanamadi")


def _extract_gemini_text(body):
    cand = ((body or {}).get("candidates") or [{}])[0]
    parts = ((cand.get("content") or {}).get("parts") or [])
    texts = [str(pt.get("text") or "") for pt in parts if isinstance(pt, dict) and pt.get("text")]
    return "\n".join(texts).strip()


def _extract_gemini_err_detail(resp):
    try:
        js = resp.json()
        msg = str(((js.get("error") or {}).get("message")) or "").strip()
        if msg:
            msg = re.sub(r"\s+", " ", msg)
            return msg[:110]
    except Exception:
        pass
    return f"HTTP {resp.status_code}"


def _build_search_candidates(all_candidates):
    """
    Google Search Grounding icin ucretsiz planda en yuksek calisma ihtimaline sahip
    Flash modellerini (Pro/Lite haric, proven Flash once) en fazla 5 modelle siralar.
    """
    preferred_search = [
        "gemini-2.5-flash",
        "gemini-3-flash-preview",
        "gemini-flash-latest",
        "gemini-2.0-flash",
    ]
    out = []
    seen = set()
    # Once anahtarda da bulunan kanitlanmis Flash modelleri
    avail_set = set(all_candidates)
    for m in preferred_search:
        if m in avail_set and m not in seen:
            seen.add(m)
            out.append(m)
    # Ardindan diger non-pro, non-lite Flash modelleri (or. 3.6-flash)
    for m in all_candidates:
        ml = m.lower()
        if m not in seen and "flash" in ml and "lite" not in ml and "pro" not in ml:
            seen.add(m)
            out.append(m)
        if len(out) >= 5:
            break
    return out[:5] if out else all_candidates[:4]


def _gemini_generate_json(prompt, gemini_key, temperature=0.3, timeout=50, use_search=False):
    """
    v11.5 Akilli ve Seffaf Gemini JSON Motoru:
    - Canli Google Search grounding modunda yalnizca Flash modellerini (Pro/Lite atlayarak)
      deneyip kanitlanmis Flash modellerine (2.5-flash / 3-flash-preview / flash-latest) oncelik verir.
    - Grounding hata verirse Google'in gercek hata mesajini kisa sekilde loglar.
    - HTTP 429 durumunda yalnizca zaten kilitli aktif modelde 1 kez kisa (4 sn) bekler;
      kesif asamasinda vakit kaybetmeden siradaki modele gecer.
    """
    if not gemini_key:
        return None, "API anahtarı yok"

    dead = _GEMINI_STATE["dead_models"]
    all_candidates = [m for m in _discover_gemini_models(gemini_key) if m not in dead]
    if not all_candidates:
        return None, "Aktif Gemini modeli kalmadı"

    if _GEMINI_STATE["active_model"] in all_candidates:
        all_candidates.remove(_GEMINI_STATE["active_model"])
        all_candidates.insert(0, _GEMINI_STATE["active_model"])

    allow_paid_grounding = (os.environ.get("GEMINI_ENABLE_WEB_GROUNDING", "").strip() == "1")
    try_search = bool(use_search) and allow_paid_grounding and (_GEMINI_STATE["search_supported"] is not False)
    modes = [True, False] if try_search else [False]
    last_err = "Uygun Gemini modeli bulunamadı"

    for search_on in modes:
        mode_cands = _build_search_candidates(all_candidates) if search_on else all_candidates
        search_err_log = []
        for model_id in mode_cands:
            if model_id in dead:
                continue
            url = f"https://generativelanguage.googleapis.com/v1beta/models/{model_id}:generateContent?key={gemini_key}"
            if search_on:
                payload = {
                    "contents": [{"parts": [{"text": prompt}]}],
                    "tools": [{"google_search": {}}],
                    "generationConfig": {"temperature": temperature},
                }
            else:
                payload = {
                    "contents": [{"parts": [{"text": prompt}]}],
                    "generationConfig": {
                        "temperature": temperature,
                        "responseMimeType": "application/json",
                    },
                }

            max_tries = 2 if (model_id == _GEMINI_STATE["active_model"]) else 1
            for attempt in range(max_tries):
                try:
                    r = requests.post(url, json=payload, timeout=timeout)
                    if r.status_code == 404:
                        dead.add(model_id)
                        last_err = f"{model_id} -> HTTP 404"
                        if search_on:
                            search_err_log.append(f"{model_id}:404")
                        break
                    if r.status_code == 403:
                        det = _extract_gemini_err_detail(r)
                        last_err = f"{model_id}({'web' if search_on else 'json'}) -> 403 ({det})"
                        if search_on:
                            search_err_log.append(f"{model_id}:403")
                        else:
                            return None, last_err
                        break
                    if r.status_code == 429:
                        det = _extract_gemini_err_detail(r)
                        last_err = f"{model_id}({'web' if search_on else 'json'}) -> 429 ({det})"
                        if search_on:
                            search_err_log.append(f"{model_id}:429")
                        if attempt == 0 and max_tries > 1:
                            time.sleep(4.0)
                            continue
                        break
                    if r.status_code == 400:
                        det = _extract_gemini_err_detail(r)
                        last_err = f"{model_id}({'web' if search_on else 'json'}) -> 400 ({det})"
                        if search_on:
                            search_err_log.append(f"{model_id}:400")
                        break
                    r.raise_for_status()
                    body = r.json()
                    text = _extract_gemini_text(body)
                    if not text:
                        last_err = f"{model_id} -> Bos yanit"
                        break
                    parsed = _parse_json_lenient(text)
                    if _GEMINI_STATE["active_model"] != model_id:
                        _GEMINI_STATE["active_model"] = model_id
                        print(f"[GEMINI MODEL] Aktif model kilitlendi: {model_id}")
                    _GEMINI_STATE["succeeded"] = True
                    if search_on:
                        _GEMINI_STATE["web_grounded"] = True
                        _GEMINI_STATE["search_supported"] = True
                    return parsed, None
                except Exception as e:
                    err_clean = re.sub(r"key=[^&\s]+", "key=***", str(e))
                    last_err = f"{model_id}({'web' if search_on else 'json'}) -> {err_clean[:120]}"
                    if search_on:
                        search_err_log.append(f"{model_id}:err")
                    break

        if search_on:
            if _GEMINI_STATE["search_supported"] is None:
                _GEMINI_STATE["search_supported"] = False
            tried_s = ", ".join(search_err_log[:5])
            print(f"[EDITOR WEB] Canli Google Search grounding atlandi [{tried_s}] ({last_err}), standart editor moduna geciliyor...")

    return None, last_err


def _get_item_model_prob_for_key(item, pk):
    """Mevcut kartin metrics sozlugunden hedef marketin simulasyon/model ihtimalini (0..1) cikarir."""
    m = item.get("metrics") or {}
    direct_map = {
        "ms1": m.get("prob_ms1"),
        "msx": m.get("prob_msx"),
        "ms2": m.get("prob_ms2"),
        "over15": m.get("prob_over15"),
        "over25": m.get("prob_over25"),
        "under25": m.get("prob_under25"),
        "under35": m.get("prob_under35"),
        "btts_yes": m.get("prob_btts"),
        "btts_no": m.get("prob_btts_no"),
    }
    if pk in direct_map and direct_map[pk] is not None:
        return max(0.05, min(0.95, float(direct_map[pk]) / 100.0))
    if pk == "dc1x" and m.get("prob_ms1") is not None and m.get("prob_msx") is not None:
        return max(0.05, min(0.95, (float(m["prob_ms1"]) + float(m["prob_msx"])) / 100.0))
    if pk == "dcx2" and m.get("prob_ms2") is not None and m.get("prob_msx") is not None:
        return max(0.05, min(0.95, (float(m["prob_ms2"]) + float(m["prob_msx"])) / 100.0))
    return None


def _is_valid_editor_pivot(item, new_pk, m_odds, is_coupon_item=True):
    """
    v11.5 SIKI PIVOT DOGRULAYICI:
    - Market canli bultende acik ve yasal oran bandinda olmali.
    - Deplasman/Alt yasakli liglere ve kupa kurallarina tam uymali.
    - Model ihtimali < %42 olan veya piyasa-model sapmasi > %17 olan ucuk pivotlari engeller.
    - Basariliysa (real_odd, consensus_conf_int) dondurur; gecersizse None doner.
    """
    if not new_pk or new_pk not in _EDITOR_ALLOWED_PIVOT_KEYS or not m_odds:
        return None
    if new_pk == item.get("pick_key"):
        return None
    lid = item.get("league_id")
    is_dom_cup = bool(item.get("is_dom_cup"))
    if new_pk in ("dcx2", "ms2", "ms2_over15", "ms2_over25", "ms2_under35", "ms2_under45"):
        if lid in NO_AWAY_PICK_LEAGUES:
            return None
    if new_pk in ("under35", "under25", "ms1_under35", "ms2_under35", "ms1_under45", "ms2_under45"):
        if lid in HIGH_TEMPO_NO_UNDER_LEAGUES or is_dom_cup:
            return None
    if new_pk == "under25":
        m_it = item.get("metrics") or {}
        tot_xg_it = safe_float(m_it.get("xg_home"), 1.5) + safe_float(m_it.get("xg_away"), 1.5)
        if lid not in UNDER25_CONTROLLED_TIER1_LEAGUES or tot_xg_it > UNDER25_MAX_XG:
            return None

    real_odd = m_odds.get(new_pk)
    if real_odd is None:
        return None
    min_o = UNDER25_MIN_ODDS if new_pk == "under25" else (SAFE_MIN_ODDS if is_coupon_item else RADAR_MIN_ODDS)
    max_o = SAFE_MAX_ODDS if is_coupon_item else 2.10
    if real_odd < min_o or real_odd > max_o:
        return None

    o_ms1 = m_odds.get("ms1")
    o_msx = m_odds.get("msx")
    o_ms2 = m_odds.get("ms2")
    if new_pk in ("dc1x", "dcx2") and (o_ms1 is None or o_msx is None or o_ms2 is None):
        return None
    if new_pk in ("dcx2", "ms2") and o_ms1 and o_ms2 and o_ms2 > o_ms1 + 0.10:
        return None
    if new_pk == "ms1" and o_ms1 and o_ms2 and o_ms1 > o_ms2 + 0.10:
        return None
    if new_pk == "dc1x" and o_ms1 and (o_ms1 <= 1.45 or o_ms1 > HOME_DC_MAX_MS1_ODD):
        return None
    if new_pk == "dcx2" and o_ms2 and (o_ms2 <= 1.45 or o_ms2 > AWAY_DC_MAX_MS2_ODD):
        return None

    mkt_p = min(0.95, IDDAA_PAYOUT_FOR_IMPLIED / real_odd)
    mdl_p = _get_item_model_prob_for_key(item, new_pk)
    if mdl_p is not None:
        if mdl_p < 0.42:
            return None
        max_piv_gap = 0.22 if new_pk == "under25" else 0.17
        if abs(mkt_p - mdl_p) > max_piv_gap:
            return None
        cons_p = (0.55 * mkt_p) + (0.45 * mdl_p)
    else:
        cons_p = mkt_p

    if is_coupon_item and cons_p < 0.50:
        return None

    conf_int = int(round(min(88, max(50, cons_p * 100.0))))
    return round(float(real_odd), 2), conf_int



# =============================================================================
# v11.5 UCRETSIZ CANLI HABER (GOOGLE NEWS RSS) + SIMULASYON ONCESI ISTIHBARAT MOTORU
# =============================================================================
def _extract_injury_summary_counts(inj_resp, home_id, away_id):
    """API-Football /injuries yanitindan (home_cnt, away_cnt, kisa_liste) cikarir."""
    if not inj_resp or not isinstance(inj_resp, list):
        return 0, 0, []
    h_players = set()
    a_players = set()
    seen = set()
    items = []
    for row in inj_resp:
        p_obj = row.get("player") or {}
        player = p_obj.get("name")
        ptype = str(p_obj.get("type") or "").strip().lower()
        reason = str(p_obj.get("reason") or "Eksik").strip()
        r_low = reason.lower()
        team_obj = row.get("team") or {}
        tid = team_obj.get("id")
        team_name = team_obj.get("name", "")
        if not player:
            continue
        is_doubtful = ("questionable" in ptype or "doubtful" in ptype or "questionable" in r_low or "doubtful" in r_low)
        if not is_doubtful:
            if tid == home_id:
                h_players.add(player)
            elif tid == away_id:
                a_players.add(player)
            if player not in seen:
                seen.add(player)
                if len(items) < 5:
                    short_team = team_name.split(" ")[0] if team_name else ""
                    items.append(f"{player} ({short_team} - {reason})")
    return len(h_players), len(a_players), items


def fetch_match_news_rss(home_name, away_name, league_id=None, max_items=4):
    """
    v11.5 UCRETSIZ CANLI MAC HABERLERI (0 API-Football kredisi, 0 Gemini arama kotasi):
    Son 72 saatlik Google News RSS basliklarindan teknik direktor degisimi, sakatlik,
    rotasyon, kadro ve hava/zemin haberlerini ceker.
    """
    if not home_name or not away_name:
        return []
    is_tr = league_id in (203, 204, 206)
    if is_tr:
        q = f'("{home_name}" OR "{away_name}") (sakat OR eksik OR kadro OR "teknik direktör" OR maç) when:3d'
        url = f"https://news.google.com/rss/search?q={quote_plus(q)}&hl=tr&gl=TR&ceid=TR:tr"
    else:
        q = f'("{home_name}" "{away_name}" OR "{home_name}" injury OR manager OR lineup OR "{away_name}" injury OR manager) when:3d'
        url = f"https://news.google.com/rss/search?q={quote_plus(q)}&hl=en-GB&gl=GB&ceid=GB:en"

    headers = {
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/128.0.0.0 Safari/537.36",
        "Accept": "application/rss+xml, application/xml, text/xml, */*",
    }
    try:
        resp = requests.get(url, headers=headers, timeout=6)
        if resp.status_code != 200 or not resp.content:
            return []
        root = ET.fromstring(resp.content)
        headlines = []
        seen_norm = set()
        h_toks = [t for t in normalize_team_name(home_name).split() if len(t) >= 3]
        a_toks = [t for t in normalize_team_name(away_name).split() if len(t) >= 3]
        for item in root.findall(".//item"):
            title = (item.findtext("title") or "").strip()
            if not title:
                continue
            low = title.lower()
            if not any(tok in low for tok in (h_toks + a_toks)):
                continue
            key = re.sub(r"[^a-z0-9]", "", low)[:42]
            if key in seen_norm:
                continue
            seen_norm.add(key)
            headlines.append(title[:145])
            if len(headlines) >= max_items:
                break
        return headlines
    except Exception:
        return []


def run_pre_sim_scout_intel(
    target_fids,
    scanned_raw_fx,
    inj_resp_cache,
    rest_map,
    standings_map,
    congested_map,
    gemini_key,
    today_iso,
    pace_seconds=1.5,
):
    """
    v11.5 ONCE ISTIHBARAT -> SONRA 5.000 SIMULASYON MIMARISI:
    Tercih secilmeden ve 5.000 simulasyon kesinlesmeden ONCE en iyi 12 aday macin:
      1) Son 72 saatlik ucretsiz Google News RSS basliklarini ceker.
      2) Sakat/cezali listesi, yorgunluk, puan durumu ve haberleri tarafsiz sekilde Gemini'ye verir
         (herhangi bir on-tercih dayatmadan!).
      3) Somut xG/tempo duzeltme katsayilari (home_xg_adj, away_xg_adj, tempo_adj) ile
         kirmizi bayrak (red_flag) ve taktik/kadro istihbaratini dondurur.
    """
    if not target_fids or not gemini_key:
        return {}

    pre_records = []
    rss_hits = 0
    for fid in target_fids:
        pair = scanned_raw_fx.get(fid)
        if not pair:
            continue
        fx, pred = pair
        tm = fx.get("teams") or {}
        lg = fx.get("league") or {}
        hid = (tm.get("home") or {}).get("id")
        aid = (tm.get("away") or {}).get("id")
        hn = (tm.get("home") or {}).get("name", "Ev")
        an = (tm.get("away") or {}).get("name", "Dep")
        lid = lg.get("id")
        lname = lg.get("name", "Lig")
        ctry = lg.get("country", "")

        h_ic, a_ic, inj_items = _extract_injury_summary_counts(inj_resp_cache.get(fid), hid, aid)
        headlines = fetch_match_news_rss(hn, an, league_id=lid, max_items=4)
        if headlines:
            rss_hits += 1

        h_st = (standings_map or {}).get((lid, hid)) or {}
        a_st = (standings_map or {}).get((lid, aid)) or {}
        st_note = f"Ev {h_st['label']} vs Dep {a_st['label']}" if (h_st.get("label") and a_st.get("label")) else None
        r_note = _format_rest_note((rest_map or {}).get(hid), (rest_map or {}).get(aid))
        c_note = (congested_map or {}).get(hid) or (congested_map or {}).get(aid)
        h_l5 = ((pred.get("teams") or {}).get("home") or {}).get("last_5") or {}
        a_l5 = ((pred.get("teams") or {}).get("away") or {}).get("last_5") or {}

        pre_records.append({
            "fid": fid,
            "match": f"{hn} - {an}",
            "league": f"{lname}" + (f" ({ctry})" if ctry and ctry != "World" else ""),
            "home_form": h_l5.get("form"),
            "away_form": a_l5.get("form"),
            "home_fortress_stadium": _is_fortress_home(hn),
            "standings": st_note,
            "rest_and_travel": r_note,
            "rotation": c_note,
            "injuries": inj_items,
            "injury_counts": f"Ev:{h_ic} / Dep:{a_ic}",
            "recent_news_headlines": headlines,
        })

    _GEMINI_STATE["rss_news_matches"] = rss_hits
    print(f"[ON-ISTIHBARAT] {len(pre_records)} aday mac icin simulasyon oncesi haber & taktik taramasi basladi (RSS haber eslesen: {rss_hits}/{len(pre_records)}).")

    intel_by_fid = {}
    batch_size = 3
    for b_idx, offset in enumerate(range(0, len(pre_records), batch_size)):
        if b_idx > 0 and pace_seconds > 0:
            time.sleep(pace_seconds)
        batch = pre_records[offset:offset + batch_size]
        dossier = []
        for l_i, rec in enumerate(batch):
            d_copy = dict(rec)
            d_copy.pop("fid", None)
            d_copy["index"] = l_i
            dossier.append(d_copy)

        prompt = (
            f"Bugünün tarihi {today_iso}. Sen maç önü futbol istihbarat ve taktik şefisin.\n"
            "Henüz HİÇBİR bahis tercihi seçilmedi ve 5.000 simülasyon henüz koşmadı. "
            "Görevin, aşağıdaki maçların haber başlıklarını (recent_news_headlines), sakat/cezalı listesini, "
            "yorgunluk/rotasyon ve taktik stil eşleşmesini tarafsız inceleyip simülasyona girecek somut sayısal etki katsayılarını belirlemek:\n\n"
            "KATSAYI KURALLARI:\n"
            "- home_xg_adj (-0.16 ile +0.10 arası): Ev sahibinin gol beklentisi düzeltmesi. "
            "(Ana golcü/oyun kurucu sakat veya ağır rotasyon -> -0.08 ile -0.14; normal/eksiksiz -> 0.0; yeni hoca veya kritik golcü dönüşü -> +0.04 ile +0.08)\n"
            "- away_xg_adj (-0.16 ile +0.10 arası): Deplasman ekibinin gol beklentisi düzeltmesi.\n"
            "- tempo_adj (-0.12 ile +0.10 arası): Maçın genel gol temposu düzeltmesi. "
            "(Fırtına/ağır zemin/iki kapalı blok derbisi -> -0.06 ile -0.10; yüksek savunma çizgisi vs hızlı kontra -> +0.04 ile +0.08; standart -> 0.0)\n"
            "- red_flag: 'none' (normal), 'caution' (kısmi rotasyon/hoca belirsizliği/hava riski), "
            "'high_risk' (sadece gerçekten ciddi kriz: ağır rotasyon, kaptan+ana golcü+kaleci birden yok, fırtına).\n\n"
            "KESİN YASAKLAR:\n"
            "- Bahis önerisi veya kesinlik ifadesi yazma; hakem yorumu yapma; 'veto/pivot/caution/approve' gibi İngilizce terimler kullanma.\n"
            "- Sadece somut verilere ve recent_news_headlines başlıklarına dayan; haber boşsa kadro ve taktik stil dengesini dürüstçe değerlendir.\n"
            "- Taraftar baskısından YALNIZCA home_fortress_stadium=true ise söz et.\n\n"
            "SADECE geçerli JSON dizisi döndür:\n"
            '[{"index": 0, "home_xg_adj": 0.0, "away_xg_adj": -0.06, "tempo_adj": 0.0, "red_flag": "none", '
            '"tactical_matchup": "en fazla 18 kelimelik somut taktik çarpışma", '
            '"scout_intel": "en fazla 18 kelimelik güncel haber/hoca/rol-bazlı eksik/hava özeti", '
            '"intel_brief": "en fazla 14 kelimelik tek satır bağlam özeti"}]\n\n'
            + json.dumps(dossier, ensure_ascii=False)
        )

        res_arr, g_err = _gemini_generate_json(prompt, gemini_key, temperature=0.25, timeout=45, use_search=False)
        if not isinstance(res_arr, list):
            print(f"[ON-ISTIHBARAT BILGI] Grup {b_idx+1} atlandi: {g_err}")
            continue
        for v in res_arr:
            if not isinstance(v, dict) or not isinstance(v.get("index"), int):
                continue
            l_i = v["index"]
            if 0 <= l_i < len(batch):
                rec = batch[l_i]
                h_a = max(-0.16, min(0.10, round(safe_float(v.get("home_xg_adj"), 0.0), 3)))
                a_a = max(-0.16, min(0.10, round(safe_float(v.get("away_xg_adj"), 0.0), 3)))
                t_a = max(-0.12, min(0.10, round(safe_float(v.get("tempo_adj"), 0.0), 3)))
                rf = str(v.get("red_flag") or "none").strip().lower()
                if rf not in ("none", "caution", "high_risk"):
                    rf = "none"
                intel_by_fid[rec["fid"]] = {
                    "home_xg_adj": h_a,
                    "away_xg_adj": a_a,
                    "tempo_adj": t_a,
                    "red_flag": rf,
                    "tactical_matchup": str(v.get("tactical_matchup") or "").strip()[:180],
                    "scout_intel": str(v.get("scout_intel") or "").strip()[:180],
                    "intel_brief": str(v.get("intel_brief") or "").strip()[:160],
                    "news_headlines": rec["recent_news_headlines"],
                    "news_count": len(rec["recent_news_headlines"]),
                }

    shifted = sum(1 for x in intel_by_fid.values() if abs(x["home_xg_adj"]) >= 0.02 or abs(x["away_xg_adj"]) >= 0.02 or abs(x["tempo_adj"]) >= 0.02)
    flagged = sum(1 for x in intel_by_fid.values() if x["red_flag"] != "none")
    print(f"[ON-ISTIHBARAT OZET] {len(intel_by_fid)} macin on-istihbarati simulasyona islendi (xG/tempo ayari: {shifted} | Risk/Temkin bayragi: {flagged}).")
    return intel_by_fid


def run_editor_intelligence_desk(
    safe_pool,
    btts_pool,
    radar_preview_items,
    market_odds_cache,
    gemini_key,
    today_iso,
    reject_reason_map=None,
    max_matches=MAX_EDITOR_INTEL_MATCHES,
    pace_seconds=2.2,
    karne_cal=None,
    pre_intel_map=None,
):
    """
    v11.5 DERIN FUTBOL EDITOR MASASI & CANLI WEB ISTIHBARATI (12 Mac = 6x2 Derin Arama / 0 API-Football Kredisi):
    1) Oncelik sirasiyla en iyi Saglam adaylari, KG Ozel adaylari ve kalan tum kontenjanla
       EN YUKSEK OLASILIKLI RADAR MACLARINI secerek gunluk 12 maclik istihbarat hakkini tam kullanir.
    2) Her 2 maclik odakli grup icin YALNIZCA GERCEKTEN IZINLI VE YASAL pivot seceneklerini
       (available_live_odds) sunar; yasakli markete pivot onerilmesini bastan onler!
    3) Editorun bir maci KG Var'dan baska bir markete (or. MS 1) cevirmesi durumunda, o maci
       KG Ozel havuzundan da otomatik dusurerek capraz kupon celiskisini sifirlar!
    4) Bir pivot herhangi bir sebeple reddedilirse celiskili editorial metni asla karta basmaz.
    """
    if not gemini_key:
        return safe_pool, btts_pool, {}

    reject_reason_map = reject_reason_map if reject_reason_map is not None else {}

    # 1) 12 maclik istihbarat masasini doldur: Once Saglam, sonra KG Ozel, kalan tum slotlar en yuksek olasilikli Radar!
    selected_entries = []
    seen_fids = set()

    for p in sorted(safe_pool, key=lambda x: x.get("score_rank", 0.0), reverse=True):
        fid = p.get("fixture_id")
        if not fid or fid in seen_fids:
            continue
        m_od = (market_odds_cache.get(fid) or ({}, False))[0]
        selected_entries.append({"fid": fid, "role": "safe", "item": p, "m_odds": m_od})
        seen_fids.add(fid)
        if len(selected_entries) >= max_matches:
            break

    if len(selected_entries) < max_matches:
        for b in sorted(btts_pool, key=lambda x: x.get("score_rank", 0.0), reverse=True):
            fid = b.get("fixture_id")
            if not fid or fid in seen_fids:
                continue
            m_od = (market_odds_cache.get(fid) or ({}, False))[0]
            selected_entries.append({"fid": fid, "role": "btts", "item": b, "m_odds": m_od})
            seen_fids.add(fid)
            if len(selected_entries) >= max_matches:
                break

    if len(selected_entries) < max_matches and radar_preview_items:
        radar_sorted = sorted(
            radar_preview_items,
            key=lambda x: (
                1 if x.get("odds_source") == "piyasa" else 0,
                x.get("confidence", 0),
                x.get("score_rank", 0.0),
            ),
            reverse=True,
        )
        for r in radar_sorted:
            fid = r.get("fixture_id")
            if not fid or fid in seen_fids:
                continue
            m_od = (market_odds_cache.get(fid) or ({}, False))[0]
            selected_entries.append({"fid": fid, "role": "radar", "item": r, "m_odds": m_od})
            seen_fids.add(fid)
            if len(selected_entries) >= max_matches:
                break

    if not selected_entries:
        return safe_pool, btts_pool, {}

    n_safe_s = sum(1 for e in selected_entries if e["role"] == "safe")
    n_btts_s = sum(1 for e in selected_entries if e["role"] == "btts")
    n_rad_s = sum(1 for e in selected_entries if e["role"] == "radar")
    print(f"[EDITOR MASASI] {len(selected_entries)}/{max_matches} mac 2'serli derin istihbarat masasina alindi (Saglam: {n_safe_s} | KG: {n_btts_s} | En Yuksek Olasilikli Radar: {n_rad_s}).")

    # 2) 2'serli derin odak gruplari (batch_size=2 -> 12 mac = 6 odakli Google Search aramasi!)
    verdicts_by_fid = {}
    batch_size = 2
    for b_idx, offset in enumerate(range(0, len(selected_entries), batch_size)):
        if b_idx > 0 and pace_seconds > 0:
            time.sleep(pace_seconds)
        batch = selected_entries[offset:offset + batch_size]
        dossier = []
        for local_i, ent in enumerate(batch):
            p = ent["item"]
            m = p.get("metrics") or {}
            m_od = ent["m_odds"] or {}
            is_cpn = (ent["role"] != "radar")
            # v11.5 ON-FILTRELI PIVOT LISTESI: Editore yalnizca kurallara tam uyan canli alternatifleri goster!
            avail_pivots = {}
            for k in sorted(_EDITOR_ALLOWED_PIVOT_KEYS):
                if k == p.get("pick_key"):
                    continue
                chk = _is_valid_editor_pivot(p, k, m_od, is_coupon_item=is_cpn)
                if chk is not None:
                    avail_pivots[k] = chk[0]

            fortress = _is_fortress_home(p.get("home", ""))
            dossier.append({
                "index": local_i,
                "role": ent["role"],
                "match": f"{p.get('home')} - {p.get('away')}",
                "league": p.get("league"),
                "kickoff_tr": p.get("kickoff"),
                "proposed_pick": p.get("pick"),
                "proposed_pick_key": p.get("pick_key"),
                "proposed_odds": p.get("odds"),
                "allowed_pivot_odds": avail_pivots,
                "sim_top_scores": m.get("sim_top_scores"),
                "sim_prob_pick_pct": m.get("sim_prob_pick"),
                "xg": f"{m.get('xg_home')} - {m.get('xg_away')}",
                "form_pct": f"{m.get('home_form_pct')}% vs {m.get('away_form_pct')}%",
                "home_unbeaten_pct": m.get("home_unbeaten_pct"),
                "home_fortress_stadium": fortress,
                "standings": m.get("standings_note"),
                "rest_and_travel": m.get("rest_note"),
                "rotation": m.get("rotation_note"),
                "injuries": p.get("injuries") or [],
                "pre_sim_tactical": ((pre_intel_map or {}).get(ent["fid"]) or {}).get("tactical_matchup") or m.get("tactical_matchup"),
                "pre_sim_scout": ((pre_intel_map or {}).get(ent["fid"]) or {}).get("scout_intel") or m.get("scout_intel"),
                "recent_news_headlines": ((pre_intel_map or {}).get(ent["fid"]) or {}).get("news_headlines") or [],
            })

        prompt = (
            f"Bugünün tarihi {today_iso}. Sen deneyimli, soğukkanlı bir profesyonel futbol baş editörü ve taktik analistisin "
            "(The Athletic / keskin piyasa ekolü).\n"
            f"Aşağıdaki {len(dossier)} maçı GÜNCEL WEB ARAMASIYLA derinlemesine araştır ve her maç için "
            "hem TAKTİK EŞLEŞME (matchup) hem de GÜNCEL İSTİHBARAT (scout) temelli somut bir editör kararı ver:\n\n"
            "1) TAKTİK EŞLEŞME (tactical_matchup — ZORUNLU):\n"
            "   'İki takım da gollü' gibi boş cümleler yazma! Sahadaki stil çarpışmasını somut söyle: "
            "yüksek savunma çizgisi vs hızlı kontra, derin blok karşısında topa sahip olup kilidi açamama, "
            "duran top zaafı, kanat/geçiş savunması dengesizliği gibi oyunu belirleyen taktik kırılmayı yaz.\n\n"
            "2) İSTİHBARAT & BAĞLAM (scout_intel — ZORUNLU):\n"
            "   - Teknik direktör: Yeni gelen hoca etkisi, koltuğu sallanan hoca, basın toplantısında rotasyon sinyali veya soyunma odası krizi var mı?\n"
            "   - Rol bazlı eksikler: Listelenen sakat/cezalılarda veya son dakika haberlerinde KAPTAN, 1. KALECİ, ANA GOLCÜ, oyun kurucu veya as stoper mi eksik, yoksa yedekler mi?\n"
            "   - Gerçek puan durumu & maçın hikâyesi: Zirve baskısı, küme düşme paniği, yerel derbi gerilimi mi yoksa hedefsiz orta sıra maçı mı?\n"
            "   - 72 saat & seyahat yorgunluğu: rest_and_travel verisine ve Avrupa/uzun deplasman uçuş yüküne bak.\n"
            "   - Hava & zemin: Maç saatinde şiddetli yağmur, fırtına/rüzgâr veya ağır zemin var mı?\n"
            "   - İç saha atmosferi: YALNIZCA home_fortress_stadium=true ise taraftar/stat baskısından söz et; "
            "home_fortress_stadium=false iken yüksek home_unbeaten_pct varsa 'taraftar atmosferi' değil sadece 'iç saha oyun disiplini/direnci' de.\n\n"
            "KESİN YASAKLAR:\n"
            "- Hakem istatistiği, kart ortalaması veya hakem yorumu YAZMA.\n"
            "- 'Geçen haftanın travması / moral çöküntüsü' gibi spekülatif hikâyeler UYDURMA; sadece somut saha/haber verisine dayan.\n"
            "- '5.000 simülasyonda en sık ... tekrarlanmıştır / görülmüştür / sergilemektedir / elde edilmiştir' gibi robotik, edilgen kalıplar ASLA kullanma!\n"
            "- KESİNLİK İFADESİ YASAĞI: 'garantiliyor', 'kaçınılmaz', 'imkansız kılıyor', 'kesin', 'banko', 'şüphesiz' kelimelerini ASLA kullanma!\n"
            "- SADE TÜRKÇE KURALI: editorial, intel_brief, tactical_matchup ve scout_intel metinlerinde 'veto', 'pivot', 'caution', 'approve' gibi İngilizce/teknik sistem terimleri ASLA yazma; 'riskli bulundu', 'daha güvenli tercihe geçildi' gibi herkesin anlayacağı sade Türkçe kullan!\n"
            "- PİVOT KURALI: Yalnızca allowed_pivot_odds sözlüğünde bulunan bir anahtara pivot yapabilirsin. "
            "allowed_pivot_odds boşsa veya uygun alternatif yoksa başka bir bahis öneren çelişkili cümle yazma; sadece caution veya veto ver!\n\n"
            "VERDİCT SEÇENEKLERİ:\n"
            "- 'approve': Taktik eşleşme + güncel istihbarat + oran güçlü biçimde örtüşüyor (adj: +1 ile +6 arası).\n"
            "- 'pivot': Mevcut tercih riskli; allowed_pivot_odds içindeki daha doğru markete geç (pivot_pick_key'e o anahtarı yaz, adj: -2 ile +3 arası).\n"
            "- 'caution': Kısmi kadro/tempo riski var, ana kupona değil ihtiyatlı banda uygun (adj: -3 ile -7 arası).\n"
            "- 'veto': Ciddi kırmızı bayrak (kaptan/ana golcü/1. kaleci yok + düşük oranlı taraf bahsi, ağır rotasyon, fırtınada 2.5 Üst, oran-risk uyumsuzluğu) — kupondan çıkar (adj: -10).\n\n"
            "ÇIKTI FORMATI: SADECE geçerli bir JSON dizisi döndür (başka açıklama yazma):\n"
            '[{"index": 0, "verdict": "approve", "adj": 3, "pivot_pick_key": null, '
            '"tactical_matchup": "en fazla 18 kelimelik somut taktik stil çarpışması", '
            '"scout_intel": "en fazla 18 kelimelik kadro/hoca/seyahat/hava/puan istihbaratı", '
            '"intel_brief": "en fazla 15 kelimelik özet bağlam notu", '
            '"editorial": "2-3 akıcı, doğal, etken Türkçe cümleyle spor yazarı üslubunda taktik çarpışma, kritik istihbarat ve tercih gerekçesi"}]\n\n'
            + json.dumps(dossier, ensure_ascii=False)
        )

        res_arr, g_err = _gemini_generate_json(prompt, gemini_key, temperature=0.35, timeout=55, use_search=True)
        if not isinstance(res_arr, list):
            print(f"[EDITOR BILGI] Grup {b_idx+1} ({offset}-{offset+len(batch)}) atlandi: {g_err}")
            continue

        for v in res_arr:
            if not isinstance(v, dict) or not isinstance(v.get("index"), int):
                continue
            l_idx = v["index"]
            if 0 <= l_idx < len(batch):
                ent = batch[l_idx]
                verdicts_by_fid[ent["fid"]] = v
                _GEMINI_STATE["intel_count"] += 1

    if not verdicts_by_fid:
        return safe_pool, btts_pool, {}

    def _enrich_metrics_from_verdict(metrics_dict, v):
        tact = str(v.get("tactical_matchup") or "").strip()[:180]
        scout = str(v.get("scout_intel") or "").strip()[:180]
        brief = str(v.get("intel_brief") or "").strip()[:160]
        if tact:
            metrics_dict["tactical_matchup"] = tact
        if scout:
            metrics_dict["scout_intel"] = scout
        if brief:
            metrics_dict["context_note"] = brief
        elif scout:
            metrics_dict["context_note"] = scout
        v_key = str(v.get("verdict") or "approve").strip().lower()
        metrics_dict["editor_verdict"] = v_key
        metrics_dict["editor_badge"] = _EDITOR_VERDICT_BADGE.get(v_key, "Editör İnceledi")
        metrics_dict["editor_grounded"] = bool(_GEMINI_STATE["web_grounded"])
        return brief or scout

    # 3) Kararlari gercekten uygula (Veto / Pivot / Caution / Approve)!
    def _apply_verdict_to_pool(pool_list, is_btts_pool=False):
        out_list = []
        vetoed = 0
        pivoted = 0
        for p in pool_list:
            fid = p.get("fixture_id")
            v = verdicts_by_fid.get(fid)
            if not v:
                out_list.append(p)
                continue
            verdict = str(v.get("verdict") or "approve").strip().lower()
            adj = max(-10, min(6, safe_int(v.get("adj"), 0)))
            brief = _enrich_metrics_from_verdict(p["metrics"], v)
            editorial = str(v.get("editorial") or "").strip()
            pivot_pk = str(v.get("pivot_pick_key") or "").strip() or None

            if verdict == "veto":
                vetoed += 1
                if fid:
                    reject_reason_map[fid] = f"Riskli Bulundu (Kupon Dışı): {brief or 'Saha içi veya kadro riski yüksek'}"
                print(f"[EDITOR VETO] {p['home']} - {p['away']} ({p['pick']} @{p['odds']}): {brief}")
                continue

            # v11.5 CAPRAZ KUPON CELISKISI KILIDI:
            # Editor bu maci KG Var'dan baska bir markete (or. MS 1) cevirdiyse KG Ozel havuzundan da cikar!
            if is_btts_pool and verdict == "pivot" and pivot_pk and pivot_pk != "btts_yes":
                vetoed += 1
                print(f"[EDITOR KG-IPTAL] {p['home']} - {p['away']}: Editor '{_PICK_KEY_TO_LABEL.get(pivot_pk, pivot_pk)}' tercihine gectigi icin KG Ozel'den cikarildi.")
                continue

            pivot_rejected = False
            if verdict == "pivot" and (not is_btts_pool) and pivot_pk:
                m_od = (market_odds_cache.get(fid) or ({}, False))[0]
                chk = _is_valid_editor_pivot(p, pivot_pk, m_od, is_coupon_item=True)
                if chk is not None:
                    new_odd, new_conf = chk
                    old_pick_name = p["pick"]
                    old_lbl = f"{old_pick_name} @{p['odds']}"
                    p["pick_key"] = pivot_pk
                    p["pick"] = _PICK_KEY_TO_LABEL.get(pivot_pk, pivot_pk)
                    p["odds"] = new_odd
                    p["odds_source"] = "piyasa"
                    p["confidence"] = new_conf
                    p["metrics"]["editor_switch"] = f"{old_pick_name} → {p['pick']}"
                    new_mdl_p = _get_item_model_prob_for_key(p, pivot_pk)
                    if new_mdl_p is not None:
                        p["metrics"]["sim_prob_pick"] = int(round(new_mdl_p * 100))
                    sctx_p = p.get("_sim_ctx") or {}
                    if sctx_p.get("top5_scores"):
                        p["metrics"]["sim_modal_hits"] = compute_modal_support(pivot_pk, sctx_p["top5_scores"])[0]
                    pivoted += 1
                    print(f"[EDITOR PIVOT] {p['home']} - {p['away']}: {old_lbl} -> {p['pick']} @{new_odd} (%{new_conf}) | {brief}")
                else:
                    pivot_rejected = True
                    adj = min(adj, -2)
                    p["ban_safe1"] = True
                    p["metrics"]["editor_badge"] = "Temkinli"
                    print(f"[EDITOR PIVOT RED] {p['home']} - {p['away']}: '{pivot_pk}' kurallara/orana uymadi -> mevcut '{p['pick']}' korundu.")

            p["score_rank"] = round(p.get("score_rank", 0.0) + adj, 2)
            if verdict == "caution" or adj <= -4:
                p["ban_safe1"] = True
            # Reddedilen pivotun celiskili yorumunu karta basma (polish adimi temiz yorum yazar)
            if editorial and not pivot_rejected:
                p["_editor_analysis"] = editorial
            out_list.append(p)
        return out_list, vetoed, pivoted

    new_btts_pool, b_veto, _ = _apply_verdict_to_pool(btts_pool, is_btts_pool=True)
    new_safe_pool, s_veto, s_piv = _apply_verdict_to_pool(safe_pool, is_btts_pool=False)

    # 4) TUM degerlendirilen maclarin kararlarini (veto edilenler dahil!) Radara tasi + guclu Radar -> Saglam 2 terfisi!
    radar_editor_map = dict(verdicts_by_fid)
    safe_fids_now = {p.get("fixture_id") for p in new_safe_pool}
    btts_fids_now = {p.get("fixture_id") for p in new_btts_pool}
    promoted_cnt = 0

    for ent in selected_entries:
        if ent["role"] != "radar":
            continue
        fid = ent["fid"]
        v = verdicts_by_fid.get(fid)
        if not v:
            continue
        verdict = str(v.get("verdict") or "").strip().lower()
        adj = max(-10, min(6, safe_int(v.get("adj"), 0)))
        editorial = str(v.get("editorial") or "").strip()
        r_item = ent["item"]

        r_pk = r_item.get("pick_key")
        r_lid = r_item.get("league_id")
        r_odd_val = float(r_item.get("odds") or 0.0)
        r_met = r_item.get("metrics") or {}
        r_tot_xg = safe_float(r_met.get("xg_home"), 1.5) + safe_float(r_met.get("xg_away"), 1.5)
        r_sim_p = safe_int(r_met.get("sim_prob_pick"), int(r_item.get("confidence") or 0))
        mkt_cal_pen = ((karne_cal or {}).get("market_adj") or {}).get(r_pk, 0.0)
        u25_promo_ok = (
            r_pk != "under25"
            or (r_lid in UNDER25_CONTROLLED_TIER1_LEAGUES and r_tot_xg <= UNDER25_MAX_XG and r_odd_val >= UNDER25_MIN_ODDS)
        )
        # v11.5 ARKA KAPI TERFI KILIDI:
        # 1) Karne cezasi yemis market (or. under25 -4.0) asla Radardan Saglam 2'ye terfi edemez!
        # 2) Dogrulanmamis egzotik alt lig (Misir 2. Lig, Irak, Urdun vb.) asla kupona terfi edemez!
        # 3) 2.5 Alt yalnizca kontrollu 1. lig + xG<=1.95 + @1.55+ sartinda terfi edebilir!
        if (
            verdict == "approve"
            and adj >= 4
            and fid not in safe_fids_now
            and fid not in btts_fids_now
            and r_item.get("odds_source") == "piyasa"
            and r_lid in KNOWN_COUPON_LEAGUES
            and mkt_cal_pen >= 0.0
            and u25_promo_ok
            and r_sim_p >= 56
            and (UNDER25_MIN_ODDS if r_pk == "under25" else SAFE_MIN_ODDS) <= r_odd_val <= SAFE_MAX_ODDS
            and int(r_item.get("confidence") or 0) >= 57
            and not is_reserve_match(r_item.get("home", ""), r_item.get("away", ""))
        ):
            promo = dict(r_item)
            promo["coupon_type"] = "safe2"
            promo["ban_safe1"] = True
            promo["is_volatile"] = False
            promo["score_rank"] = round(max(MIN_SAFE2_SCORE + 0.8, (promo.get("confidence", 58) + 12.0 + adj)), 2)
            promo["metrics"] = dict(r_item.get("metrics") or {})
            brief = _enrich_metrics_from_verdict(promo["metrics"], v)
            promo["metrics"]["editor_verdict"] = "approve_promoted"
            promo["metrics"]["editor_badge"] = _EDITOR_VERDICT_BADGE["approve_promoted"]
            if editorial:
                promo["_editor_analysis"] = editorial
            new_safe_pool.append(promo)
            safe_fids_now.add(fid)
            promoted_cnt += 1
            print(f"[EDITOR TERFI] Radar -> Saglam 2 Havuzu: {promo['home']} - {promo['away']} ({promo['pick']} @{promo['odds']}) | {brief}")

    g_tag = "Canli Web Araması" if _GEMINI_STATE["web_grounded"] else "Analitik Mod"
    print(
        f"[EDITOR OZET] {len(verdicts_by_fid)} mac 2'serli derin masada degerlendirildi ({g_tag}) | "
        f"Veto: {s_veto + b_veto} | Pivot: {s_piv} | Radar->Saglam Terfi: {promoted_cnt}"
    )
    return new_safe_pool, new_btts_pool, radar_editor_map


def apply_editor_verdict_to_radar_entry(r_entry, v, m_odds):
    """Editor Masasi'ndan gecen Radar (veya kupondan veto edilip Radara dusen) macina taktik/istihbarat/pivot/yorum isler."""
    if not r_entry or not v:
        return
    verdict = str(v.get("verdict") or "").strip().lower()
    adj = max(-10, min(6, safe_int(v.get("adj"), 0)))
    tact = str(v.get("tactical_matchup") or "").strip()[:180]
    scout = str(v.get("scout_intel") or "").strip()[:180]
    brief = str(v.get("intel_brief") or "").strip()[:160] or scout
    editorial = str(v.get("editorial") or "").strip()
    pivot_pk = str(v.get("pivot_pick_key") or "").strip() or None

    if tact:
        r_entry["metrics"]["tactical_matchup"] = tact
    if scout:
        r_entry["metrics"]["scout_intel"] = scout
    if brief:
        r_entry["metrics"]["context_note"] = brief
    r_entry["metrics"]["editor_verdict"] = verdict
    r_entry["metrics"]["editor_badge"] = _EDITOR_VERDICT_BADGE.get(verdict, "Editör İnceledi")
    r_entry["metrics"]["editor_grounded"] = bool(_GEMINI_STATE["web_grounded"])

    pivot_rejected = False
    if verdict == "pivot" and pivot_pk and m_odds:
        chk = _is_valid_editor_pivot(r_entry, pivot_pk, m_odds, is_coupon_item=False)
        if chk is not None:
            new_odd, new_conf = chk
            old_pick_name = r_entry["pick"]
            old_lbl = f"{old_pick_name} @{r_entry['odds']}"
            r_entry["pick_key"] = pivot_pk
            r_entry["pick"] = _PICK_KEY_TO_LABEL.get(pivot_pk, pivot_pk)
            r_entry["odds"] = new_odd
            r_entry["odds_source"] = "piyasa"
            r_entry["confidence"] = new_conf
            r_entry["metrics"]["editor_switch"] = f"{old_pick_name} → {r_entry['pick']}"
            new_mdl_p = _get_item_model_prob_for_key(r_entry, pivot_pk)
            if new_mdl_p is not None:
                r_entry["metrics"]["sim_prob_pick"] = int(round(new_mdl_p * 100))
            if r_entry.get("_r_top5_scores"):
                r_entry["metrics"]["sim_modal_hits"] = compute_modal_support(pivot_pk, r_entry["_r_top5_scores"])[0]
            # v11.5 STALE FILTER_REASON FIX: Yeni tercih icin kupon disi gerekcesini yeniden hesapla (eski marketin sebebi kalmasin!)
            if r_entry.get("_radar_diag_ctx"):
                r_entry["filter_reason"] = diagnose_radar_pick_rejection(
                    {"pick": r_entry["pick"], "pick_key": pivot_pk},
                    r_entry["_radar_diag_ctx"],
                    m_odds,
                    "",
                )
            else:
                r_entry["filter_reason"] = f"Editör güncellemesi ({old_pick_name} → {r_entry['pick']}) • Radar takip bandında"
            print(f"[RADAR TERCIH] {r_entry['home']} - {r_entry['away']}: {old_lbl} -> {r_entry['pick']} @{new_odd} (%{new_conf}) | {brief}")
        else:
            pivot_rejected = True
            r_entry["confidence"] = max(48, int(r_entry.get("confidence", 55)) - 2)
            r_entry["metrics"]["editor_badge"] = "Temkinli"
            print(f"[RADAR TERCIH RED] {r_entry['home']} - {r_entry['away']}: '{pivot_pk}' reddedildi -> '{r_entry['pick']}' korundu, celiskili yorum atlandi.")
    elif verdict == "veto":
        r_entry["confidence"] = max(45, int(r_entry.get("confidence", 55)) - 6)
        cur_fr = str(r_entry.get("filter_reason") or "")
        if not cur_fr.startswith("Riskli Bulundu (Kupon Dışı):"):
            r_entry["filter_reason"] = f"Editör Risk Uyarısı: {brief or 'Saha içi veya kadro riski yüksek'}"
    elif adj != 0:
        r_entry["confidence"] = max(48, min(88, int(r_entry.get("confidence", 55)) + max(-4, min(4, adj // 2))))

    # Reddedilen pivotun celiskili editorial metnini karta YAZMA; maybe_polish_with_gemini tutarli yorum yazsin!
    if editorial and not pivot_rejected:
        r_entry["analysis"] = editorial
        r_entry["_editor_analysis"] = editorial


def evaluate_candidates_with_gemini_jury(candidates_pool, gemini_key, reject_reason_map=None, max_eval=14):
    """Geriye donuk uyumluluk koprusu (testler ve tekil cagrilar icin)."""
    new_s, _, _ = run_editor_intelligence_desk(
        candidates_pool, [], [], {}, gemini_key,
        datetime.now(TR_TZ).strftime("%Y-%m-%d"),
        reject_reason_map=reject_reason_map,
        max_matches=min(max_eval, MAX_EDITOR_INTEL_MATCHES),
        pace_seconds=0.0,
    )
    return new_s


def select_two_safe_coupons(safe_pool):
    """
    v11.5 DINAMIK 3-4 MACLIK SAF KALITE KUPON SECICI (Lig Basi Sinir YOK):
    - Filtreleri gecen yeterli kaliteli mac varsa once 4+4, yoksa 4+3 / 3+4, yoksa 3+3 ciftini secer.
    - Daha az kaliteli aday olan gunlerde (1-5 mac) zorla doldurma yapmadan once Saglam 1'i
      (en fazla 4 mac), kalanlarla Saglam 2'yi doldurur.
    - Kupon icinde once en fazla 2 ayni market cesitliligi aranir, gerekirse 3'e esnetilir.
    - Kalite tabaninin (MIN_SAFE2_SCORE) altindaki hicbir mac zorla kupona alinmaz.
    """
    seen_fids = set()
    qualified = []
    for item in sorted(safe_pool, key=lambda x: x["score_rank"], reverse=True):
        fid = item.get("fixture_id")
        if fid in seen_fids:
            continue
        if item.get("score_rank", 0.0) < MIN_SAFE2_SCORE:
            continue
        seen_fids.add(fid)
        qualified.append(item)

    if not qualified:
        return [], []

    top_pool = qualified[:15]
    n_pool = len(top_pool)

    def is_s1_eligible(p):
        return (
            not p.get("is_volatile")
            and not p.get("ban_safe1")
            and p.get("score_rank", 0.0) >= MIN_SAFE1_SCORE
        )

    def coupon_valid(idxs, strict_safe1, max_market_local=2, max_o25_s1=1):
        mk_cnt = defaultdict(int)
        for i in idxs:
            p = top_pool[i]
            if strict_safe1 and not is_s1_eligible(p):
                return False
            pk_i = p["pick_key"]
            mk_cnt[pk_i] += 1
            if strict_safe1 and pk_i == "over25" and mk_cnt[pk_i] > max_o25_s1:
                return False
            if mk_cnt[pk_i] > max_market_local:
                return False
        return True

    def group_quality(idxs):
        grp = [top_pool[i] for i in idxs]
        avg_sc = sum(p["score_rank"] for p in grp) / len(grp)
        # Saat farki kaliteyi asla ezmez (0.001 esitlik bozucu)
        tie_pen = _time_spread_penalty(grp) * 0.001
        return round(avg_sc, 4), -tie_pen

    def finalize_group(idxs, coupon_tag):
        grp = []
        for i in idxs:
            c = dict(top_pool[i])
            c["coupon_type"] = coupon_tag
            grp.append(c)
        grp.sort(key=_kickoff_minutes)
        return grp

    # 1) 6+ kaliteli aday varsa sirasiyla (4+4) -> (4+3) -> (3+4) -> (3+3) ciftlerini dene
    s1_max = SAFE1_COUPON_SIZE
    s2_max = SAFE2_COUPON_SIZE
    target_pairs = []
    if s1_max >= 4 and s2_max >= 4:
        target_pairs.extend([(4, 4), (4, 3), (3, 4), (3, 3)])
    elif s1_max >= 3 and s2_max >= 3:
        target_pairs.append((3, 3))
    else:
        target_pairs.append((s1_max, s2_max))

    for k1_req, k2_req in target_pairs:
        if n_pool < (k1_req + k2_req):
            continue
        for max_mk_cap, max_o25_s1 in ((2, 1), (2, 2), (3, 2)):
            c1_list = []
            for comb in combinations(range(n_pool), k1_req):
                if coupon_valid(comb, strict_safe1=True, max_market_local=max_mk_cap, max_o25_s1=max_o25_s1):
                    mask = 0
                    for i in comb:
                        mask |= (1 << i)
                    avg_sc, tie_val = group_quality(comb)
                    c1_list.append((avg_sc, tie_val, mask, comb))
            if not c1_list:
                continue

            c2_list = []
            for comb in combinations(range(n_pool), k2_req):
                if coupon_valid(comb, strict_safe1=False, max_market_local=max_mk_cap, max_o25_s1=max_mk_cap):
                    mask = 0
                    for i in comb:
                        mask |= (1 << i)
                    avg_sc, tie_val = group_quality(comb)
                    c2_list.append((avg_sc, tie_val, mask, comb))
            if not c2_list:
                continue

            c1_list.sort(key=lambda x: (x[0], x[1]), reverse=True)
            c2_list.sort(key=lambda x: (x[0], x[1]), reverse=True)
            best_pair = None
            best_key = None
            for avg1, tie1, m1, comb1 in c1_list:
                if best_key is not None and avg1 < best_key[0]:
                    break
                for avg2, tie2, m2, comb2 in c2_list:
                    if (m1 & m2) != 0:
                        continue
                    cand_key = (avg1, avg2, tie1 + tie2)
                    if best_key is None or cand_key > best_key:
                        best_key = cand_key
                        best_pair = (comb1, comb2)
                    break

            if best_pair is not None:
                return finalize_group(best_pair[0], "safe1"), finalize_group(best_pair[1], "safe2")

    # 2) Daha az kaliteli mac olan gunlerde (1-5 mac) zorla doldurma YOK!
    # Oncelik Saglam 1'i (en fazla 4 mac) doldurmak; kalanlarla Saglam 2 (en fazla 4 mac) olusturulur.
    s1_indices = [i for i in range(n_pool) if is_s1_eligible(top_pool[i])]
    chosen_s1 = ()
    if s1_indices:
        target1 = min(SAFE1_COUPON_SIZE, len(s1_indices))
        for k_try in range(target1, 0, -1):
            for max_mk_cap, max_o25_s1 in ((2, 1), (2, 2), (3, 2)):
                best_c1 = None
                best_k1 = None
                for comb in combinations(s1_indices, k_try):
                    if not coupon_valid(comb, strict_safe1=True, max_market_local=max_mk_cap, max_o25_s1=max_o25_s1):
                        continue
                    k1 = group_quality(comb)
                    if best_k1 is None or k1 > best_k1:
                        best_k1 = k1
                        best_c1 = comb
                if best_c1 is not None:
                    chosen_s1 = best_c1
                    break
            if chosen_s1:
                break

    used_set = set(chosen_s1)
    rem_indices = [i for i in range(n_pool) if i not in used_set]
    chosen_s2 = ()
    if rem_indices:
        target2 = min(SAFE2_COUPON_SIZE, len(rem_indices))
        for k_try in range(target2, 0, -1):
            for max_mk_cap in (2, 3):
                best_c2 = None
                best_k2 = None
                for comb in combinations(rem_indices, k_try):
                    if not coupon_valid(comb, strict_safe1=False, max_market_local=max_mk_cap):
                        continue
                    k2 = group_quality(comb)
                    if best_k2 is None or k2 > best_k2:
                        best_k2 = k2
                        best_c2 = comb
                if best_c2 is not None:
                    chosen_s2 = best_c2
                    break
            if chosen_s2:
                break

    return finalize_group(chosen_s1, "safe1"), finalize_group(chosen_s2, "safe2")

def select_btts_coupon(btts_pool, max_size=BTTS_COUPON_SIZE):
    """
    v11.5 Alternatif 4'lu KG Var Ozel Kuponu secici (Lig Basi Sinir YOK):
    - Sadece 1.28-1.80 yasal oran bandinda piyasa onayi alan ve siki KG Var
      kriterlerini gecen en yuksek kaliteli maclari saf puan sirasiyla alir.
    """
    seen_fids = set()
    qualified = []
    for item in sorted(btts_pool, key=lambda x: x["score_rank"], reverse=True):
        fid = item.get("fixture_id")
        if fid in seen_fids:
            continue
        if item.get("score_rank", 0.0) < MIN_BTTS_COUPON_SCORE:
            continue
        seen_fids.add(fid)
        qualified.append(item)

    if not qualified:
        return []

    chosen = []
    for item in qualified[:max_size]:
        c = dict(item)
        c["coupon_type"] = "btts"
        chosen.append(c)

    chosen.sort(key=_kickoff_minutes)
    return chosen


def calc_total_odds(picks):
    if not picks:
        return 0.0
    prod = 1.0
    for p in picks:
        prod *= max(1.01, float(p.get("odds") or 1.01))
    return round(prod, 2)


def build_rule_based_turkish_analysis(p):
    m = p["metrics"]
    total_xg = round(m["xg_home"] + m["xg_away"], 2)
    pk = p["pick_key"]
    parts = []

    top_sc = m.get("sim_top_scores") or []
    sim_n = m.get("sim_runs") or SIM_RUNS
    m_hits = m.get("sim_modal_hits")
    sim_p = m.get("sim_prob_pick")
    if top_sc:
        sim_n_txt = f"{sim_n:,}".replace(",", ".")
        hit_txt = f" — '{p['pick']}' senaryoların %{sim_p}'inde tuttu" if sim_p else ""
        _tr_acc = {0: "0'ı", 1: "1'i", 2: "2'si", 3: "3'ü", 4: "4'ü", 5: "5'i"}
        cov_txt = f" (ilk 5 skorun {_tr_acc.get(m_hits, str(m_hits))} uyumlu)" if m_hits is not None else ""
        parts.append(f"🎲 {sim_n_txt} simülasyon: En sık skorlar {', '.join(top_sc[:3])}{hit_txt}{cov_txt}.")

    if pk == "under35":
        cs_txt = ""
        if m.get("home_cs_pct") is not None and m.get("away_cs_pct") is not None:
            cs_txt = f" Gol yememe oranları %{m['home_cs_pct']} / %{m['away_cs_pct']}."
        parts.append(f"Kontrollü ve düşük patlama riskli eşleşme: toplam {total_xg} xG ({m['xg_home']} - {m['xg_away']}), 3.5 Alt %{m['prob_under35']}.{cs_txt}")
    elif pk == "under25":
        parts.append(f"Savunma dengesi yüksek eşleşme: toplam {total_xg} xG ve %{m['prob_under25']} 2.5 Alt (3.5 Alt %{m['prob_under35']}) öne çıkıyor.")
    elif pk == "over15":
        parts.append(f"Hücum üretimi istikrarlı maç: toplam {total_xg} xG ({m['xg_home']} - {m['xg_away']}), 1.5 Üst %{m['prob_over15']} seviyesinde.")
    elif pk == "over25":
        parts.append(f"Yüksek gollü tempo beklentisi: toplam {total_xg} xG ({m['xg_home']} - {m['xg_away']}) ile 2.5 Üst %{m['prob_over25']} ve canlı piyasa @{p['odds']} uyumlu.")
    elif pk == "btts_yes":
        h2h_btts_txt = f" Son {m['h2h_count']} karşılaşmanın {m['h2h_btts']}'inde karşılıklı gol oldu." if (m.get("h2h_count", 0) >= 3 and m.get("h2h_btts", 0) >= 2) else ""
        cs_txt = f" Gol yememe oranları %{m['home_cs_pct']} / %{m['away_cs_pct']}." if (m.get("home_cs_pct") is not None and m.get("away_cs_pct") is not None) else ""
        parts.append(f"İki takımın da skor üretip gol yediği açık eşleşme: {m['xg_home']} - {m['xg_away']} xG dengesiyle KG Var %{m['prob_btts']} ve canlı piyasa @{p['odds']} yönünde uyumlu.{cs_txt}{h2h_btts_txt}")
    elif pk == "home_over15":
        parts.append(f"Baskın ev sahibi hücum profili: {p['home']} için {m['xg_home']} xG (son 5 form %{m['home_form_pct']}); düz galibiyet oranı çok düşük kaldığı için temkinli 'Ev 1.5 Üst' (@{p['odds']}) tercih edildi.")
    elif pk == "away_over15":
        parts.append(f"Yüksek deplasman hücum gücü: {p['away']} için {m['xg_away']} xG (son 5 form %{m['away_form_pct']}); düz galibiyet yerine skora karşı tamponlu 'Dep 1.5 Üst' (@{p['odds']}) öne çıkıyor.")
    elif pk == "ms1_over15":
        parts.append(f"Ağır ev favorisi ve gollü tempo: {p['home']} %{m['prob_ms1']} galibiyet ihtimali ve {m['xg_home']} xG ile baskın; düşük düz oran yerine 'MS 1 & 1.5 Üst' (@{p['odds']}) seçildi.")
    elif pk == "ms2_over15":
        parts.append(f"Ağır deplasman favorisi ve gollü tempo: {p['away']} %{m['prob_ms2']} galibiyet ihtimali ve {m['xg_away']} xG ile baskın; düşük düz oran yerine 'MS 2 & 1.5 Üst' (@{p['odds']}) seçildi.")
    elif pk == "ms1_over25":
        parts.append(f"Ağır ev favorisi ve yüksek gol beklentisi: {p['home']} %{m['prob_ms1']} galibiyet ve toplam {total_xg} xG (2.5 Üst %{m['prob_over25']}) ile öne çıkıyor; yasal piyasada 'MS 1 & 2.5 Üst' (@{p['odds']}) yakalandı.")
    elif pk == "ms2_over25":
        parts.append(f"Ağır deplasman favorisi ve yüksek gol beklentisi: {p['away']} %{m['prob_ms2']} galibiyet ve toplam {total_xg} xG (2.5 Üst %{m['prob_over25']}) ile öne çıkıyor; yasal piyasada 'MS 2 & 2.5 Üst' (@{p['odds']}) yakalandı.")
    elif pk == "ms1_under35":
        parts.append(f"Kontrollü ev favorisi: {p['home']} %{m['prob_ms1']} galibiyet ve toplam {total_xg} xG (3.5 Alt %{m['prob_under35']}) ile az gollü üstünlük profili çiziyor; canlı piyasada 'MS 1 & 3.5 Alt' (@{p['odds']}) öne çıktı.")
    elif pk == "ms2_under35":
        parts.append(f"Kontrollü deplasman favorisi: {p['away']} %{m['prob_ms2']} galibiyet ve toplam {total_xg} xG (3.5 Alt %{m['prob_under35']}) ile az gollü üstünlük profili çiziyor; canlı piyasada 'MS 2 & 3.5 Alt' (@{p['odds']}) öne çıktı.")
    elif pk == "ms1_under45":
        parts.append(f"Net ev favorisi ve dengeli skor bandı: {p['home']} %{m['prob_ms1']} galibiyet ihtimali ve toplam {total_xg} xG ile baskın; düşük düz oran yerine 'MS 1 & 4.5 Alt' (@{p['odds']}) seçildi.")
    elif pk == "ms2_under45":
        parts.append(f"Net deplasman favorisi ve dengeli skor bandı: {p['away']} %{m['prob_ms2']} galibiyet ihtimali ve toplam {total_xg} xG ile baskın; düşük düz oran yerine 'MS 2 & 4.5 Alt' (@{p['odds']}) seçildi.")
    else:
        dom_txt = ""
        if pk in ("ms1", "dc1x") and m.get("home_unbeaten_pct") is not None:
            dom_txt = f" Ev sahibinin iç sahada kaybetmeme oranı %{m['home_unbeaten_pct']}."
        elif pk in ("ms2", "dcx2") and m.get("away_unbeaten_pct") is not None:
            dom_txt = f" Deplasman ekibinin dış sahada kaybetmeme oranı %{m['away_unbeaten_pct']}."
        parts.append(f"Son 5 maç formu %{m['home_form_pct']} - %{m['away_form_pct']} ve 1-X-2 dağılımı %{m['prob_ms1']}/%{m['prob_msx']}/%{m['prob_ms2']}; model ve yasal piyasa '{p['pick']}' (@{p['odds']}) yönünde hemfikir.{dom_txt}")

    if m["h2h_avg_goals"] is not None and m["h2h_count"] >= 3:
        parts.append(f"Son {m['h2h_count']} karşılaşmada maç başı {m['h2h_avg_goals']} gol ortalaması görüldü.")

    ctx_bits = []
    if m.get("standings_note"):
        ctx_bits.append(m["standings_note"])
    if m.get("rest_note"):
        ctx_bits.append(m["rest_note"])
    elif m.get("rotation_note"):
        ctx_bits.append(f"Fikstür: {m['rotation_note']}")
    if ctx_bits:
        parts.append(f"📊 Bağlam: {' • '.join(ctx_bits)}.")

    if m.get("context_note"):
        parts.append(f"📝 Editör notu: {m['context_note']}.")

    if p["injuries"]:
        parts.append(f"Eksikler: {', '.join(p['injuries'][:2])}.")

    return " ".join(parts)


def maybe_polish_with_gemini(picks, gemini_key):
    """
    v11.5 SPOR YAZARI / EDITOR USLUBU ZENGINLESTIRICI:
    - Editor Masasi'ndan zaten canli web istihbaratli yorum almis maclara dokunmaz.
    - Kalan Radar maclarini makine sablonundan cikarip akici, etken, somut Turkce
      spor editoru uslubuyla yeniden yazar.
    """
    if not gemini_key or not picks:
        return

    need_polish = [p for p in picks if not p.get("_editor_analysis")]
    if not need_polish:
        return

    chunk_size = 12
    polished_total = 0

    for offset in range(0, len(need_polish), chunk_size):
        chunk = need_polish[offset:offset + chunk_size]
        compact = []
        for local_i, p in enumerate(chunk):
            m = p.get("metrics") or {}
            compact.append({
                "index": local_i,
                "coupon": "Sağlam 1" if p["coupon_type"] == "safe1" else ("Sağlam 2" if p["coupon_type"] == "safe2" else ("KG Var Özel" if p["coupon_type"] == "btts" else "Lig & Avrupa Radarı")),
                "match": f"{p['home']} - {p['away']}",
                "league": p["league"],
                "pick": p["pick"],
                "odds": p["odds"],
                "xg": f"{m.get('xg_home')} - {m.get('xg_away')}",
                "form_pct": f"{m.get('home_form_pct')}% / {m.get('away_form_pct')}%",
                "top_scores": m.get("sim_top_scores"),
                "home_unbeaten_pct": m.get("home_unbeaten_pct"),
                "home_fortress": _is_fortress_home(p.get("home", "")),
                "h2h_avg_goals": m.get("h2h_avg_goals"),
                "standings": m.get("standings_note"),
                "rest": m.get("rest_note"),
                "context_note": m.get("context_note"),
                "injuries": p.get("injuries") or [],
            })

        prompt = (
            f"Aşağıdaki {len(chunk)} futbol maçı için deneyimli bir spor yazarı / futbol editörü diliyle "
            "2-3 kısa, akıcı, doğal ve etken Türkçe cümlelik maç analizi yaz.\n"
            "KURALLAR:\n"
            "- '5.000 simülasyonda en sık ... tekrarlanmıştır / görülmüştür / elde edilmiştir / sergilemektedir' gibi robotik, edilgen makine kalıplarını KESİNLİKLE kullanma!\n"
            "- Hakem veya spekülatif 'geçen hafta travması' gibi yorumlar yapma.\n"
            "- Seyirci baskısından YALNIZCA home_fortress=true ise söz et.\n"
            "- Maçın sahada nasıl bir senaryoda akacağını (tempo, gol üretimi, savunma dengesi, eksik etkisi) ve tercihin mantığını sade, canlı bir editör diliyle anlat.\n"
            "- 'garantiliyor', 'kaçınılmaz', 'imkansız kılıyor', 'kesin', 'banko', 'şüphesiz' gibi kesinlik ifadeleri veya bahis jargonu (EV vb.) KESİNLİKLE kullanma.\n"
            'Sadece geçerli bir JSON dizisi döndür: [{"index": 0, "analysis": "..."}, ...].\n\n'
            + json.dumps(compact, ensure_ascii=False)
        )

        arr, g_err = _gemini_generate_json(prompt, gemini_key, temperature=0.45, timeout=45, use_search=False)
        if isinstance(arr, list):
            for item in arr:
                if not isinstance(item, dict):
                    continue
                idx = item.get("index")
                txt = (item.get("analysis") or "").strip()
                if isinstance(idx, int) and 0 <= idx < len(chunk) and txt:
                    chunk[idx]["analysis"] = txt
                    polished_total += 1
        else:
            print(f"[BILGI] Gemini editor dili ({offset}-{offset+len(chunk)}) atlandi: {g_err}")

    if polished_total > 0:
        print(f"[OK] Gemini ile {polished_total}/{len(need_polish)} ek Radar macinin editor yorumu yazildi.")


ALL_COMMUNITY_MARKET_KEYS = (
    # Ana
    "ms1", "msx", "ms2", "dc1x", "dc12", "dcx2", "btts_yes", "btts_no",
    # Gol
    "over15", "under15", "over25", "under25", "over35", "under35",
    "goals_01", "goals_23", "goals_4p",
    # Takim
    "home_over05", "home_over15", "home_over25",
    "away_over05", "away_over15", "away_over25",
    # Yari
    "home_win_half", "away_win_half",
    "ht_ms1", "ht_msx", "ht_ms2", "ht_over05", "ht_over15",
    # Kombine
    "over25_btts_yes", "under25_btts_no", "dc1x_over15", "dcx2_over15",
    "ms1_over15", "ms2_over15", "ms1_over25", "ms2_over25",
    "ms1_under35", "ms2_under35", "ms1_under45", "ms2_under45",
)


def _half_grid_probs(lh_half, la_half):
    w1 = dx = w2 = o05 = o15 = 0.0
    for h in range(7):
        ph = poisson_pmf(lh_half, h)
        for a in range(7):
            p = ph * poisson_pmf(la_half, a)
            if h > a:
                w1 += p
            elif h == a:
                dx += p
            else:
                w2 += p
            if h + a >= 1:
                o05 += p
            if h + a >= 2:
                o15 += p
    s = (w1 + dx + w2) or 1.0
    return w1 / s, dx / s, w2 / s, min(0.98, o05 / s), min(0.98, o15 / s)


def _poiss_grid_for_live_fit(lh, la):
    p1 = px = p2 = o15 = o25 = u35 = u45 = btts = 0.0
    g01 = g23 = g4p = 0.0
    ho05 = ho15 = ho25 = ao05 = ao15 = ao25 = 0.0
    o25_btts = u25_nobtts = dc1x_o15 = dcx2_o15 = 0.0
    m1o15 = m2o15 = m1o25 = m2o25 = m1u35 = m2u35 = m1u45 = m2u45 = 0.0
    for h in range(9):
        ph = poisson_pmf(lh, h)
        for a in range(9):
            p = ph * poisson_pmf(la, a)
            tot = h + a
            if h > a:
                p1 += p
                if tot >= 2:
                    m1o15 += p
                    dc1x_o15 += p
                if tot >= 3:
                    m1o25 += p
                if tot <= 3:
                    m1u35 += p
                if tot <= 4:
                    m1u45 += p
            elif h == a:
                px += p
                if tot >= 2:
                    dc1x_o15 += p
                    dcx2_o15 += p
            else:
                p2 += p
                if tot >= 2:
                    m2o15 += p
                    dcx2_o15 += p
                if tot >= 3:
                    m2o25 += p
                if tot <= 3:
                    m2u35 += p
                if tot <= 4:
                    m2u45 += p
            if tot >= 2:
                o15 += p
            if tot >= 3:
                o25 += p
            if tot <= 3:
                u35 += p
            if tot <= 4:
                u45 += p
            if tot <= 1:
                g01 += p
            elif tot <= 3:
                g23 += p
            else:
                g4p += p
            if h >= 1:
                ho05 += p
            if h >= 2:
                ho15 += p
            if h >= 3:
                ho25 += p
            if a >= 1:
                ao05 += p
            if a >= 2:
                ao15 += p
            if a >= 3:
                ao25 += p
            if h >= 1 and a >= 1:
                btts += p
                if tot >= 3:
                    o25_btts += p
            else:
                if tot <= 2:
                    u25_nobtts += p
    s = (p1 + px + p2) or 1.0
    # 1. yari (~%44 gol) ve 2. yari (~%56 gol) dagilimi
    ht1, htx, ht2, hto05, hto15 = _half_grid_probs(0.44 * lh, 0.44 * la)
    sh1, _shx, sh2, _sho05, _sho15 = _half_grid_probs(0.56 * lh, 0.56 * la)
    home_win_half = 1.0 - (1.0 - ht1) * (1.0 - sh1)
    away_win_half = 1.0 - (1.0 - ht2) * (1.0 - sh2)
    return {
        "ms1": p1 / s, "msx": px / s, "ms2": p2 / s,
        "dc1x": (p1 + px) / s, "dc12": (p1 + p2) / s, "dcx2": (p2 + px) / s,
        "btts_yes": btts / s, "btts_no": max(0.01, 1.0 - (btts / s)),
        "over15": o15 / s, "under15": max(0.01, 1.0 - (o15 / s)),
        "over25": o25 / s, "under25": max(0.01, 1.0 - (o25 / s)),
        "over35": max(0.01, 1.0 - (u35 / s)), "under35": u35 / s,
        "goals_01": g01 / s, "goals_23": g23 / s, "goals_4p": g4p / s,
        "home_over05": ho05 / s, "home_over15": ho15 / s, "home_over25": ho25 / s,
        "away_over05": ao05 / s, "away_over15": ao15 / s, "away_over25": ao25 / s,
        "home_win_half": home_win_half, "away_win_half": away_win_half,
        "ht_ms1": ht1, "ht_msx": htx, "ht_ms2": ht2, "ht_over05": hto05, "ht_over15": hto15,
        "over25_btts_yes": o25_btts / s, "under25_btts_no": u25_nobtts / s,
        "dc1x_over15": dc1x_o15 / s, "dcx2_over15": dcx2_o15 / s,
        "ms1_over15": m1o15 / s, "ms2_over15": m2o15 / s,
        "ms1_over25": m1o25 / s, "ms2_over25": m2o25 / s,
        "ms1_under35": m1u35 / s, "ms2_under35": m2u35 / s,
        "ms1_under45": m1u45 / s, "ms2_under45": m2u45 / s,
    }


def complete_live_community_odds(live_odds):
    """
    %100 CANLI IDDAA / NESINE BAZLI ORAN TAMAMLAYICI (Sifir Sahte Model Orani!):
    - Canli bultende dogrudan acik olan her marketin birebir canli oranini korur.
    - Eger macin gercek canli 1-X-2 (ms1, msx, ms2) oranlari mevcutsa, on bultende acilmayan
      yan/kombine marketleri SADECE bu canli piyasa oranlarina (ve varsa canli 2.5 Alt/Ust'e)
      oturtulan (lam_home, lam_away) ile hesaplar; kupa/sifir-mac istatistigine ASLA bakmaz!
    - Canli 1-X-2 yoksa SADECE mevcut gercek canli marketleri dondurur; hic canli oran yoksa {} doner.
    """
    live = {
        k: round(safe_float(v), 2)
        for k, v in (live_odds or {}).items()
        if k in ALL_COMMUNITY_MARKET_KEYS and safe_float(v, 0.0) >= 1.02
    }
    if not live:
        return {}, []

    live_keys = sorted(live.keys())
    has_1x2 = all(k in live for k in ("ms1", "msx", "ms2"))
    if not has_1x2:
        return live, live_keys

    i1, ix, i2 = 1.0 / live["ms1"], 1.0 / live["msx"], 1.0 / live["ms2"]
    s_inv = i1 + ix + i2
    if s_inv < 1.02 or s_inv > 1.32:
        return live, live_keys
    t1, tx, t2 = i1 / s_inv, ix / s_inv, i2 / s_inv
    payout = max(0.84, min(0.92, 1.0 / s_inv))

    # Canli 2.5 Alt/Ust varsa gercek piyasa gol temposunu (lam_tot) cikar
    lam_tot = 2.65
    if "over25" in live and "under25" in live:
        io, iu = 1.0 / live["over25"], 1.0 / live["under25"]
        p_o25 = max(0.08, min(0.92, io / (io + iu)))
        lam_tot = _solve_lambda_from_prob(p_o25, is_over=True, k_line=3)
    elif "over25" in live:
        p_o25 = max(0.10, min(0.90, payout / live["over25"]))
        lam_tot = _solve_lambda_from_prob(p_o25, is_over=True, k_line=3)
    elif "under25" in live:
        p_u25 = max(0.10, min(0.90, payout / live["under25"]))
        lam_tot = _solve_lambda_from_prob(p_u25, is_over=False, k_line=2)
    elif "under35" in live:
        p_u35 = max(0.20, min(0.94, payout / live["under35"]))
        lam_tot = _solve_lambda_from_prob(p_u35, is_over=False, k_line=3)

    # Canli 1-X-2 guc dengesine (t1 - t2) gore (lam_h, lam_a) paylastir
    target_diff = t1 - t2
    lo_r, hi_r = 0.04, 0.96
    for _ in range(26):
        mid_r = (lo_r + hi_r) / 2.0
        pm_try = _poiss_grid_for_live_fit(mid_r * lam_tot, (1.0 - mid_r) * lam_tot)
        if (pm_try["ms1"] - pm_try["ms2"]) < target_diff:
            lo_r = mid_r
        else:
            hi_r = mid_r
    r_best = (lo_r + hi_r) / 2.0
    pm = _poiss_grid_for_live_fit(r_best * lam_tot, (1.0 - r_best) * lam_tot)

    out = {}
    for k in ALL_COMMUNITY_MARKET_KEYS:
        if k in live:
            out[k] = live[k]
        else:
            p_k = max(0.025, min(0.96, pm[k]))
            cal = round(max(1.02, min(25.0, payout / p_k)), 2)
            if k == "dc1x":
                cal = round(max(1.02, min(live["ms1"] - 0.02, 1.0 / (i1 + ix))), 2)
            elif k == "dc12":
                cal = round(max(1.02, 1.0 / (i1 + i2)), 2)
            elif k == "dcx2":
                cal = round(max(1.02, min(live["ms2"] - 0.02, 1.0 / (i2 + ix))), 2)
            elif k.startswith("ms1_"):
                cal = max(cal, round(live["ms1"] + 0.08, 2))
            elif k.startswith("ms2_"):
                cal = max(cal, round(live["ms2"] + 0.08, 2))
            out[k] = round(cal, 2)

    return out, live_keys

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

    force_rescan = os.environ.get("FORCE_RESCAN", "").strip() == "1"
    if (not force_rescan) and already_refreshed_this_morning(out_path, today_iso):
        print(f"[BULTEN KORUNDU] {today_iso} gununun sabah bulteni zaten hazir. Bultene dokunulmadan sadece bekleyen kullanici tahminleri sonuclandiriliyor...")
        grade_all_pending_supabase(today_iso, api_key)
        return

    print(f"[BASLADI] {today_iso} ({now_tr.strftime('%H:%M')} TR) 2x(3-4) Saglam Kupon Motoru v11.6 (TR/Avrupa <=23:45 • Tam Akilli Filtre)...")

    # 1. Canli Iddaa & Nesine yasal bulteni (0 API-Football kredisi!)
    legal_bulten = fetch_turkish_legal_bulten()
    has_live_legal = len(legal_bulten) > 0

    # 2. Gunun fiksturu (1 API-Football istegi)
    fixtures = api_get("/fixtures", {"date": today_iso, "timezone": "Europe/Istanbul"}, api_key)
    if not fixtures:
        print("[UYARI] API-Football'dan fikstur donmedi. Mevcut dosya korunuyor.", file=sys.stderr)
        return

    # 3. Dunun bot sonuclarini tek istekte karnele
    scorecard, scorecard_history, prefetched_by_date = update_yesterday_scorecard(out_path, karne_path, today_iso, api_key)
    prefetched_by_date[today_iso] = fixtures

    # 3b. Tum gecmis bekleyen Supabase kullanici tahminlerini ayni fiksturle (0 ek kredi!) sonuclandir
    grade_all_pending_supabase(today_iso, api_key, prefetched_by_date)

    # 4a. Kendi karnesinden ogrenen otomatik kalibrasyon (0 API kredisi!)
    karne_cal = compute_karne_calibration(scorecard_history)

    # 4b. Gercek yorgunluk (son 72 saatte mac oynayanlar: max +2 API istegi) & Avrupa/Kupa rotasyon
    rest_map = detect_team_rest_days(now_tr, api_key, prefetched_by_date)
    congested_map = detect_congested_teams(now_tr, api_key, prefetched_by_date)

    rem = API_QUOTA["remaining"]
    rem_for_budget = max(0, rem - 6) if (rem is not None and rem >= 30) else rem
    max_cands, max_fallback_odds, max_inj_precheck = compute_dynamic_budget(rem_for_budget, has_live_legal)
    print(f"[KOTA] Kalan hak: {rem}/{API_QUOTA['limit']} | Canli Yasal Bulten: {len(legal_bulten)} mac -> Plan: {max_cands} mac tara, {max_inj_precheck} finalist on-sakatlik, max {max_fallback_odds} yedek /odds")

    if max_cands <= 0:
        # Gunluk /predictions hakki bitse bile, az once cekilen fixtures + bedava canli Iddaa bulteniyle all_matches'i guncelle!
        if os.path.exists(out_path) and legal_bulten:
            try:
                with open(out_path, "r", encoding="utf-8") as f_p:
                    prev_doc = json.load(f_p)
                if prev_doc.get("date") == today_iso:
                    now_ts_z = int(now_tr.timestamp())
                    allowed_z = set(TR_EU_TIER1_LEAGUES.keys()) | set(TR_EU_TIER2_LEAGUES.keys()) | set(MAJOR_DOMESTIC_CUPS) | set(LOW_DAY_BACKUP_LEAGUES.keys())
                    fresh_all = []
                    for fx in fixtures:
                        st_z = ((fx.get("fixture") or {}).get("status") or {}).get("short")
                        k_ts_z = (fx.get("fixture") or {}).get("timestamp") or 0
                        lid_z = (fx.get("league") or {}).get("id")
                        if st_z != "NS" or k_ts_z <= now_ts_z + 300:
                            continue
                        if lid_z not in allowed_z and not is_european_domestic_cup(fx):
                            continue
                        tm_z = fx.get("teams") or {}
                        h_z = (tm_z.get("home") or {}).get("name", "")
                        a_z = (tm_z.get("away") or {}).get("name", "")
                        m_od_z = lookup_legal_odds_for_match(h_z, a_z, k_ts_z, legal_bulten)
                        f_od_z, l_keys_z = complete_live_community_odds(m_od_z)
                        if not f_od_z:
                            continue
                        dt_z = datetime.fromtimestamp(k_ts_z, tz=TR_TZ)
                        lg_z = fx.get("league") or {}
                        c_z = lg_z.get("country", "")
                        fresh_all.append({
                            "fixture_id": (fx.get("fixture") or {}).get("id"),
                            "league_id": lid_z,
                            "league": f"{lg_z.get('name', 'Lig')}" + (f" ({c_z})" if c_z and c_z != "World" else ""),
                            "kickoff": dt_z.strftime("%H:%M"),
                            "kickoff_ts": k_ts_z,
                            "home": h_z,
                            "away": a_z,
                            "odds": f_od_z,
                            "live_odds_keys": l_keys_z,
                        })
                    if fresh_all:
                        fresh_all.sort(key=lambda x: (x.get("kickoff_ts") or 0, x.get("fixture_id") or 0))
                        prev_doc["all_matches"] = fresh_all
                        prev_doc["updated_at"] = now_tr.strftime("%d.%m.%Y %H:%M")
                        with open(out_path, "w", encoding="utf-8") as f_w:
                            json.dump(prev_doc, f_w, ensure_ascii=False, indent=2)
                        print(f"[KOTA KORUMA] Mevcut kuponlar korundu; {len(fresh_all)} macin canli Iddaa/Nesine oranlari guncellendi.")
                        return
            except Exception as e:
                print(f"[BILGI] Dusuk kota bulten guncelleme atlandi: {e}")
        print("[UYARI] Yeterli gunluk API hakki kalmadi. Mevcut bulten korunuyor.", file=sys.stderr)
        return

    now_ts = int(now_tr.timestamp())
    upcoming = [
        f for f in fixtures
        if ((f.get("fixture") or {}).get("status") or {}).get("short") == "NS"
        and (((f.get("fixture") or {}).get("timestamp") or 0) > now_ts + 900)
    ]
    # v11.5 Bitmis / bayat hayalet maclari (or. dun gece biten Benfica B - Sporting CP B) hemen ele!
    upcoming = filter_stale_finished_upcoming(upcoming, now_tr, prefetched_by_date)

    candidates, used_emergency = select_diverse_candidates(upcoming, today_iso, max_cands, MAX_PER_LEAGUE_SCAN, legal_bulten=legal_bulten)
    scanned_leagues = sorted(set((f.get("league") or {}).get("name", "?") for f in candidates))
    region_lbl = "Acil Yedek Dahil" if used_emergency else "TR & Avrupa <=23:45"
    print(f"[BILGI] {len(upcoming)} baslamamis mac bulundu ({region_lbl}). {len(scanned_leagues)} ligden {len(candidates)} mac taraniyor...")

    # 4c. Aktif en buyuk 6 ligin puan durumu & hedef baskisi (/standings — max 6 API kredisi)
    standings_map = fetch_standings_for_top_leagues(candidates, api_key, max_leagues=6)

    # 5. Adaylar icin /predictions cek (dakikalik 10 istek limiti korumali!)
    evaluated = {}
    safe_pre = []
    uefa_raw = {}           # Tum taranan UEFA (CL/EL/ECL) maclarini Avrupa Radari icin sakla (0 ekstra kredi)
    scanned_raw_fx = {}     # Tum taranan maclari topluluk yorumcu bulteni (all_matches) icin sakla (0 ekstra kredi)
    reject_reason_map = {}  # Elenme gerekcelerini kaydet
    market_odds_cache = {}
    min_reserve = max_fallback_odds + max_inj_precheck + 3

    scanned_actual = 0
    for fx in candidates:
        if API_QUOTA["remaining"] is not None and API_QUOTA["remaining"] <= min_reserve:
            print(f"[KOTA KORUMA] Kalan hak {API_QUOTA['remaining']}; tarama {scanned_actual}. macta durduruldu.")
            break
        fid = (fx.get("fixture") or {}).get("id")
        if not fid:
            continue
        lid = (fx.get("league") or {}).get("id")
        pred_list = api_get("/predictions", {"fixture": fid}, api_key)
        scanned_actual += 1
        if not pred_list:
            continue
        scanned_raw_fx[fid] = (fx, pred_list[0])
        if lid in RADAR_FEATURED_LEAGUES:
            uefa_raw[fid] = (fx, pred_list[0])
        tm_s = fx.get("teams") or {}
        h_s = (tm_s.get("home") or {}).get("name", "")
        a_s = (tm_s.get("away") or {}).get("name", "")
        k_ts_s = (fx.get("fixture") or {}).get("timestamp") or 0
        m_odds_pre = lookup_legal_odds_for_match(h_s, a_s, k_ts_s, legal_bulten)
        if m_odds_pre:
            market_odds_cache[fid] = (m_odds_pre, True)
        info = evaluate_fixture_safe_angles(fx, pred_list[0], congested_map, market_odds_dict=m_odds_pre, rest_map=rest_map, standings_map=standings_map)
        if info is not None:
            evaluated[fid] = info
            safe_pre.append((info["safe_angles"][0]["pre_score"], fid))
        elif lid in RADAR_FEATURED_LEAGUES:
            reject_reason_map[fid] = "Sıkı ön istatistik eşiklerini geçemedi"

    # 6. Canli Iddaa/Nesine piyasa onayiyla (anti-tuzak filtresiyle) puanla
    safe_pre.sort(key=lambda x: x[0], reverse=True)
    btts_pool = []               # Alternatif 4'lu KG Var ozel havuzu (rezerv takimlar burada serbest!)
    scored_safe_angles = {}      # fid -> [(sc, info, m_odds), ...] tum onayli resmi acilar
    live_matched_count = 0
    fallback_odds_used = 0
    rejected_trap_count = 0

    for _, fid in safe_pre:
        info = evaluated[fid]
        if fid in market_odds_cache:
            m_odds, is_live = market_odds_cache[fid]
        else:
            m_odds = lookup_legal_odds_for_match(info["home"], info["away"], info["kickoff_ts"], legal_bulten)
            is_live = len(m_odds) > 0
        if is_live:
            live_matched_count += 1
        elif fallback_odds_used < max_fallback_odds and (API_QUOTA["remaining"] is None or API_QUOTA["remaining"] > 6):
            odds_resp = api_get("/odds", {"fixture": fid}, api_key)
            m_odds = extract_all_market_odds(odds_resp)
            fallback_odds_used += 1

        market_odds_cache[fid] = (m_odds, is_live)

        # 6a) Alternatif 4'lu KG Var ozel havuzu (dogrulanmamis egzotik alt ligler haric; rezerv/B takimlar canli bultende serbest)
        if info.get("is_unvetted_league"):
            rejected_trap_count += 1
            reject_reason_map[fid] = "Dar gün yedek lig taraması (yalnızca Radar)"
            continue

        allow_btts_for_match = (not info.get("is_reserve_match")) or is_live or (len(legal_bulten) < 20)
        for ang in info["safe_angles"]:
            if ang["pick_key"] == "btts_yes" and allow_btts_for_match:
                sc_b = score_safe_angle_with_market(
                    ang, m_odds, info, is_live_iddaa=is_live, min_score_floor=MIN_BTTS_COUPON_SCORE, karne_cal=karne_cal
                )
                if sc_b:
                    b_pick = build_final_pick(info, sc_b, m_odds)
                    b_pick["coupon_type"] = "btts"
                    btts_pool.append(b_pick)

        # 6b) Resmi SAĞLAM 1 & SAĞLAM 2 aday acilari: Rezerv/B takimlari ve 3./4. alt ligler resmi kuponlara alinmaz!
        if info.get("is_reserve_match"):
            rejected_trap_count += 1
            if info.get("league_id") in RADAR_FEATURED_LEAGUES:
                reject_reason_map[fid] = "Rezerv/B takım maçı (yalnızca KG 4'lü havuzunda)"
            continue
        if info.get("league_id") in NO_COUPON_LOWER_LEAGUES:
            rejected_trap_count += 1
            reject_reason_map[fid] = "3./4. alt lig maçı (yalnızca Radar)"
            continue

        valid_angles = []
        for ang in info["safe_angles"]:
            sc = score_safe_angle_with_market(ang, m_odds, info, is_live_iddaa=is_live, karne_cal=karne_cal)
            if sc:
                valid_angles.append(sc)
        if valid_angles:
            valid_angles.sort(key=lambda x: x["final_score"], reverse=True)
            scored_safe_angles[fid] = (valid_angles, info, m_odds)
        else:
            rejected_trap_count += 1
            if info.get("league_id") in RADAR_FEATURED_LEAGUES:
                reject_reason_map[fid] = diagnose_strict_rejection(info, m_odds, is_live)

    # 7a. SAKATLIK KONTROLU (Once en iyi KG ve Saglam adaylari — her mac en fazla 1 kez cekilir!)
    inj_resp_cache = {}
    inj_checked_count = 0
    btts_inj_cap = min(5, max_inj_precheck)

    btts_pool.sort(key=lambda x: x["score_rank"], reverse=True)
    filtered_btts_pool = []
    for item in btts_pool:
        fid = item["fixture_id"]
        if fid in inj_resp_cache:
            keep_b = apply_preselection_injury_filter(item, inj_resp_cache[fid])
            if not keep_b:
                continue
        elif inj_checked_count < btts_inj_cap and (API_QUOTA["remaining"] is None or API_QUOTA["remaining"] > 5):
            inj = api_get("/injuries", {"fixture": fid}, api_key)
            inj_resp_cache[fid] = inj
            inj_checked_count += 1
            keep_b = apply_preselection_injury_filter(item, inj)
            if not keep_b:
                continue
        filtered_btts_pool.append(item)

    # 7b. SAĞLAM aday havuzunu olustur & sakatlik kontrolunu yap
    safe_pool_raw = []
    for fid, (valid_angles, info, m_odds) in scored_safe_angles.items():
        if valid_angles:
            safe_pool_raw.append(build_final_pick(info, valid_angles[0], m_odds))

    safe_pool_raw.sort(key=lambda x: x["score_rank"], reverse=True)
    filtered_pool = []
    for item in safe_pool_raw:
        fid = item["fixture_id"]
        if fid in inj_resp_cache:
            keep = apply_preselection_injury_filter(item, inj_resp_cache[fid])
            if not keep:
                if item.get("league_id") in RADAR_FEATURED_LEAGUES:
                    reject_reason_map[fid] = "Sakatlık/eksik kadro filtresinden elendi"
                continue
        elif inj_checked_count < max_inj_precheck and (API_QUOTA["remaining"] is None or API_QUOTA["remaining"] > 3):
            inj = api_get("/injuries", {"fixture": fid}, api_key)
            inj_resp_cache[fid] = inj
            inj_checked_count += 1
            keep = apply_preselection_injury_filter(item, inj)
            if not keep:
                if item.get("league_id") in RADAR_FEATURED_LEAGUES:
                    reject_reason_map[fid] = "Sakatlık/eksik kadro filtresinden elendi"
                continue
        filtered_pool.append(item)

    # 7c-PRE. v11.5 ONCE ISTIHBARAT (RSS HABER + KADRO + TAKTIK) -> SONRA 5.000 YENIDEN SIMULASYON!
    pre_intel_fids = []
    pre_intel_seen = set()
    for p_it in filtered_pool:
        fid_p = p_it.get("fixture_id")
        if fid_p and fid_p not in pre_intel_seen:
            pre_intel_fids.append(fid_p)
            pre_intel_seen.add(fid_p)
            if len(pre_intel_fids) >= MAX_EDITOR_INTEL_MATCHES:
                break
    if len(pre_intel_fids) < MAX_EDITOR_INTEL_MATCHES:
        for b_it in filtered_btts_pool:
            fid_b = b_it.get("fixture_id")
            if fid_b and fid_b not in pre_intel_seen:
                pre_intel_fids.append(fid_b)
                pre_intel_seen.add(fid_b)
                if len(pre_intel_fids) >= MAX_EDITOR_INTEL_MATCHES:
                    break

    radar_initial_candidates = []
    for rfid, (rfx, rpred) in scanned_raw_fx.items():
        if rfid in pre_intel_seen:
            continue
        rm_odds, r_live = market_odds_cache.get(rfid, ({}, False))
        if not rm_odds:
            tm_r = rfx.get("teams") or {}
            rm_odds = lookup_legal_odds_for_match(
                (tm_r.get("home") or {}).get("name", ""),
                (tm_r.get("away") or {}).get("name", ""),
                (rfx.get("fixture") or {}).get("timestamp") or 0,
                legal_bulten,
            )
            r_live = len(rm_odds) > 0
            market_odds_cache[rfid] = (rm_odds, r_live)
        if not rm_odds:
            continue
        r_tmp = build_uefa_radar_entry(
            rfx, rpred, rm_odds, r_live,
            reject_reason_map.get(rfid) or "",
            congested_map, rest_map=rest_map, standings_map=standings_map,
        )
        if r_tmp is not None:
            radar_initial_candidates.append(r_tmp)

    radar_initial_candidates.sort(
        key=lambda x: (1 if x.get("odds_source") == "piyasa" else 0, x.get("confidence", 0), x.get("score_rank", 0.0)),
        reverse=True,
    )
    for r_c in radar_initial_candidates:
        if len(pre_intel_fids) >= MAX_EDITOR_INTEL_MATCHES:
            break
        rfid_c = r_c.get("fixture_id")
        if rfid_c and rfid_c not in pre_intel_seen:
            pre_intel_fids.append(rfid_c)
            pre_intel_seen.add(rfid_c)

    for tfid in pre_intel_fids:
        if tfid not in inj_resp_cache and inj_checked_count < max_inj_precheck and (API_QUOTA["remaining"] is None or API_QUOTA["remaining"] > 4):
            inj_resp_cache[tfid] = api_get("/injuries", {"fixture": tfid}, api_key)
            inj_checked_count += 1

    pre_intel_map = run_pre_sim_scout_intel(
        pre_intel_fids,
        scanned_raw_fx,
        inj_resp_cache,
        rest_map,
        standings_map,
        congested_map,
        gemini_key,
        today_iso,
    )

    # Istihbarat katsayilarini 5.000 SIMULASYONA besleyip bu 12 maci YENIDEN degerlendir!
    if pre_intel_map:
        resim_safe_map = {x["fixture_id"]: x for x in filtered_pool}
        resim_btts_map = {x["fixture_id"]: x for x in filtered_btts_pool}
        for tfid, p_intel in pre_intel_map.items():
            pair_t = scanned_raw_fx.get(tfid)
            if not pair_t:
                continue
            tfx, tpred = pair_t
            tm_t = tfx.get("teams") or {}
            thid = (tm_t.get("home") or {}).get("id")
            taid = (tm_t.get("away") or {}).get("id")
            h_ic_t, a_ic_t, _ = _extract_injury_summary_counts(inj_resp_cache.get(tfid), thid, taid)
            tm_odds, t_live = market_odds_cache.get(tfid, ({}, False))

            new_info = evaluate_fixture_safe_angles(
                tfx, tpred, congested_map,
                market_odds_dict=tm_odds,
                rest_map=rest_map,
                standings_map=standings_map,
                pre_intel=p_intel,
                inj_counts=(h_ic_t, a_ic_t),
            )
            rf_flag = p_intel.get("red_flag", "none")
            rf_brief = p_intel.get("intel_brief") or p_intel.get("scout_intel") or "Saha içi veya kadro riski yüksek"

            if rf_flag == "high_risk":
                resim_safe_map.pop(tfid, None)
                resim_btts_map.pop(tfid, None)
                reject_reason_map[tfid] = f"Riskli Bulundu (Kupon Dışı): {rf_brief}"
                continue

            if new_info is None:
                resim_safe_map.pop(tfid, None)
                resim_btts_map.pop(tfid, None)
                continue

            evaluated[tfid] = new_info
            if not new_info.get("is_unvetted_league"):
                allow_b_t = (not new_info.get("is_reserve_match")) or t_live or (len(legal_bulten) < 20)
                new_b_pick = None
                for ang in new_info["safe_angles"]:
                    if ang["pick_key"] == "btts_yes" and allow_b_t:
                        sc_bt = score_safe_angle_with_market(
                            ang, tm_odds, new_info, is_live_iddaa=t_live, min_score_floor=MIN_BTTS_COUPON_SCORE, karne_cal=karne_cal
                        )
                        if sc_bt:
                            new_b_pick = build_final_pick(new_info, sc_bt, tm_odds)
                            new_b_pick["coupon_type"] = "btts"
                            if tfid in inj_resp_cache:
                                _, _, new_b_pick["injuries"] = _extract_injury_summary_counts(inj_resp_cache[tfid], thid, taid)
                            if rf_flag == "caution":
                                new_b_pick["score_rank"] = round(new_b_pick["score_rank"] - 3.5, 2)
                                new_b_pick["ban_safe1"] = True
                            break
                if new_b_pick:
                    resim_btts_map[tfid] = new_b_pick
                else:
                    resim_btts_map.pop(tfid, None)

                if (not new_info.get("is_reserve_match")) and (new_info.get("league_id") not in NO_COUPON_LOWER_LEAGUES):
                    v_angs_t = []
                    for ang in new_info["safe_angles"]:
                        sc_t = score_safe_angle_with_market(ang, tm_odds, new_info, is_live_iddaa=t_live, karne_cal=karne_cal)
                        if sc_t:
                            v_angs_t.append(sc_t)
                    if v_angs_t:
                        v_angs_t.sort(key=lambda x: x["final_score"], reverse=True)
                        scored_safe_angles[tfid] = (v_angs_t, new_info, tm_odds)
                        new_s_pick = build_final_pick(new_info, v_angs_t[0], tm_odds)
                        if tfid in inj_resp_cache:
                            _, _, new_s_pick["injuries"] = _extract_injury_summary_counts(inj_resp_cache[tfid], thid, taid)
                        if rf_flag == "caution":
                            new_s_pick["score_rank"] = round(new_s_pick["score_rank"] - 3.5, 2)
                            new_s_pick["ban_safe1"] = True
                        resim_safe_map[tfid] = new_s_pick
                    else:
                        resim_safe_map.pop(tfid, None)
                        if new_info.get("league_id") in RADAR_FEATURED_LEAGUES:
                            reject_reason_map[tfid] = diagnose_strict_rejection(new_info, tm_odds, t_live)

        filtered_pool = sorted(resim_safe_map.values(), key=lambda x: x["score_rank"], reverse=True)
        filtered_btts_pool = sorted(resim_btts_map.values(), key=lambda x: x["score_rank"], reverse=True)

    # 7c. ISTIHBARAT SONRASI RADAR ON-IZLEMESI (guncel 5.000 simulasyonlarla!)
    radar_preview_items = []
    pre_seen_fids = {x["fixture_id"] for x in filtered_pool} | {x["fixture_id"] for x in filtered_btts_pool}
    for rfid, (rfx, rpred) in scanned_raw_fx.items():
        if rfid in pre_seen_fids:
            continue
        rm_odds, r_live = market_odds_cache.get(rfid, ({}, False))
        if not rm_odds:
            continue
        rtm_p = rfx.get("teams") or {}
        rh_ic_p, ra_ic_p, r_inj_p = _extract_injury_summary_counts(
            inj_resp_cache.get(rfid), (rtm_p.get("home") or {}).get("id"), (rtm_p.get("away") or {}).get("id")
        )
        r_prev = build_uefa_radar_entry(
            rfx, rpred, rm_odds, r_live,
            reject_reason_map.get(rfid) or "",
            congested_map, rest_map=rest_map, standings_map=standings_map,
            pre_intel=pre_intel_map.get(rfid), inj_counts=(rh_ic_p, ra_ic_p),
        )
        if r_prev is not None:
            if r_inj_p:
                r_prev["injuries"] = r_inj_p
            radar_preview_items.append(r_prev)

    # 7d. v11.5 NIHAI EDITOR MASASI (Istihbaratla guncellenmis 5.000 simulasyon ustunden son karar & yorum!)
    filtered_pool, filtered_btts_pool, radar_editor_map = run_editor_intelligence_desk(
        filtered_pool,
        filtered_btts_pool,
        radar_preview_items,
        market_odds_cache,
        gemini_key,
        today_iso,
        reject_reason_map=reject_reason_map,
        max_matches=MAX_EDITOR_INTEL_MATCHES,
        karne_cal=karne_cal,
        pre_intel_map=pre_intel_map,
    )

    # 7e. ONCE 4'LU KG VAR KUPONUNU SEC; sonra Saglam havuzundan ayni macin KG/2.5 Ust cakismasini dus!
    btts_picks = select_btts_coupon(filtered_btts_pool, max_size=BTTS_COUPON_SIZE)
    btts_selected_fids = {p["fixture_id"] for p in btts_picks}

    dedup_safe_pool = []
    for p in filtered_pool:
        fid = p["fixture_id"]
        if fid in btts_selected_fids and p.get("pick_key") in ("btts_yes", "over25"):
            # Bu macin baska onayli guclu acisi (or. 1X / 3.5 Alt) varsa ona gec, yoksa KG Ozel'e birak
            alt_tuple = scored_safe_angles.get(fid)
            rem_angles = [sc for sc in (alt_tuple[0] if alt_tuple else []) if sc["pick_key"] not in ("btts_yes", "over25")]
            if rem_angles:
                alt_pick = build_final_pick(alt_tuple[1], rem_angles[0], alt_tuple[2])
                if fid in inj_resp_cache:
                    apply_preselection_injury_filter(alt_pick, inj_resp_cache[fid])
                dedup_safe_pool.append(alt_pick)
            else:
                if p.get("league_id") in RADAR_FEATURED_LEAGUES:
                    reject_reason_map[fid] = "KG Var Özel (4'lü) kuponuna ayrıldı"
        else:
            dedup_safe_pool.append(p)
    filtered_pool = dedup_safe_pool

    print(f"[PIYASA ONAY OZET] {len(evaluated)} aday | {live_matched_count} canli Iddaa eslesmesi | {len(btts_picks)} KG4 secildi | {len(filtered_pool)} saglam aday | {rejected_trap_count} tuzak/uyumsuz/rezerv elendi")

    # 8. Saf kalite sirasiyla 2x(3-4) Saglam Kupon sec (KG4 maclariyla ayni KG Var secimi cakismaz!)
    safe1_picks, safe2_picks = select_two_safe_coupons(filtered_pool)
    all_picks = safe1_picks + safe2_picks

    s1_window = _format_time_window(safe1_picks)
    s2_window = _format_time_window(safe2_picks)
    btts_window = _format_time_window(btts_picks)

    # 9. Resmi kuponlar ve 4'lu KG Var kuponu icin analiz metni uret ve gecici ic bayraklari temizle
    official_by_fid = {}
    for pick in all_picks:
        if pick.get("_editor_analysis"):
            pick["analysis"] = pick["_editor_analysis"]
        else:
            pick["analysis"] = build_rule_based_turkish_analysis(pick)
        for k_tmp in ("home_id", "away_id", "is_tier1", "is_volatile", "ban_safe1", "injury_checked", "_sim_ctx", "_m_odds"):
            pick.pop(k_tmp, None)
        official_by_fid[pick["fixture_id"]] = pick
        u35_txt = f" | 3.5 Alt @{pick['metrics'].get('odd_under35')}" if pick["metrics"].get("odd_under35") else ""
        print(f"[SECILDI] [{pick['coupon_type'].upper():5s}] {pick['home']} - {pick['away']} ({pick['league']} {pick['kickoff']}) | {pick['pick']} @{pick['odds']} ({pick['odds_source']}) | Uzlasma %{pick['confidence']}{u35_txt}")

    btts_extra_for_gemini = []
    for bpick in btts_picks:
        if bpick.get("_editor_analysis"):
            bpick["analysis"] = bpick["_editor_analysis"]
        else:
            bpick["analysis"] = build_rule_based_turkish_analysis(bpick)
        for k_tmp in ("home_id", "away_id", "is_tier1", "is_volatile", "ban_safe1", "injury_checked", "_sim_ctx", "_m_odds"):
            bpick.pop(k_tmp, None)
        off_same = official_by_fid.get(bpick["fixture_id"])
        if not (off_same and off_same.get("pick_key") == "btts_yes"):
            btts_extra_for_gemini.append(bpick)
        print(f"[KG-OZEL] [KG4  ] {bpick['home']} - {bpick['away']} ({bpick['league']} {bpick['kickoff']}) | {bpick['pick']} @{bpick['odds']} ({bpick['odds_source']}) | Uzlasma %{bpick['confidence']}")

    # 10. AVRUPA RADARI (Tum taranan CL/EL/ECL maclari — 0 ekstra API kredisi!)
    uefa_radar = []
    radar_only_items = []
    filtered_fids = {x["fixture_id"] for x in filtered_pool}

    for fid, (fx, pred_payload) in uefa_raw.items():
        if fid in official_by_fid:
            off = official_by_fid[fid]
            is_s1 = (off.get("coupon_type") == "safe1")
            r_entry = dict(off)
            r_entry["kickoff_ts"] = (fx.get("fixture") or {}).get("timestamp") or 0
            r_entry["status"] = "in_safe1" if is_s1 else "in_safe2"
            r_entry["status_label"] = "✅ SAĞLAM 1'DE" if is_s1 else "✅ SAĞLAM 2'DE"
            r_entry["filter_reason"] = "Sıkı piyasa ve kalite kriterlerini geçti"
            uefa_radar.append(r_entry)
        else:
            if fid in market_odds_cache:
                m_odds, is_live = market_odds_cache[fid]
            else:
                tm = fx.get("teams") or {}
                h_nm = (tm.get("home") or {}).get("name", "")
                a_nm = (tm.get("away") or {}).get("name", "")
                k_ts = (fx.get("fixture") or {}).get("timestamp") or 0
                m_odds = lookup_legal_odds_for_match(h_nm, a_nm, k_ts, legal_bulten)
                is_live = len(m_odds) > 0

            lid = (fx.get("league") or {}).get("id")
            if fid in filtered_fids:
                reason = "Resmi kupon sıralamasının dışında kaldı"
            else:
                reason = reject_reason_map.get(fid) or "Sıkı piyasa/kalite kriterlerini geçemedi"

            tm_r10 = fx.get("teams") or {}
            rh10, ra10, rinj10 = _extract_injury_summary_counts(
                inj_resp_cache.get(fid), (tm_r10.get("home") or {}).get("id"), (tm_r10.get("away") or {}).get("id")
            )
            r_entry = build_uefa_radar_entry(
                fx, pred_payload, m_odds, is_live, reason, congested_map,
                rest_map=rest_map, standings_map=standings_map,
                pre_intel=pre_intel_map.get(fid), inj_counts=(rh10, ra10),
            )
            if r_entry is not None:
                if rinj10:
                    r_entry["injuries"] = rinj10
                uefa_radar.append(r_entry)
                radar_only_items.append(r_entry)

    # 10b. DIGER AVRUPA LIGLERINDEN SAGLAM ADAYLARI (0 ekstra kredi — ilk 6 disinda kalan en kaliteli Avrupa maclari!)
    radar_seen_fids = {r["fixture_id"] for r in uefa_radar}
    eu_cand_added = 0
    for cand_item in filtered_pool:
        if eu_cand_added >= MAX_EU_CANDIDATES_IN_RADAR:
            break
        cfid = cand_item.get("fixture_id")
        if not cfid or cfid in official_by_fid or cfid in radar_seen_fids:
            continue
        c_entry = dict(cand_item)
        c_entry["coupon_type"] = "radar"
        c_entry["status"] = "eu_candidate"
        c_entry["status_label"] = "⭐ AVRUPA SAĞLAM ADAYI"
        c_entry["filter_reason"] = "Sağlam kupon kriterlerini geçti; resmi kupon sıralamasının hemen dışında kaldı"
        fx_pair = scanned_raw_fx.get(cfid)
        if fx_pair:
            c_entry["kickoff_ts"] = (fx_pair[0].get("fixture") or {}).get("timestamp") or 0
        if c_entry.get("_editor_analysis"):
            c_entry["analysis"] = c_entry["_editor_analysis"]
        else:
            c_entry["analysis"] = build_rule_based_turkish_analysis(c_entry)
        for k_tmp in ("home_id", "away_id", "is_tier1", "is_volatile", "ban_safe1", "injury_checked", "_sim_ctx", "_m_odds"):
            c_entry.pop(k_tmp, None)
        uefa_radar.append(c_entry)
        radar_only_items.append(c_entry)
        radar_seen_fids.add(cfid)
        eu_cand_added += 1

    if eu_cand_added > 0:
        print(f"[AVRUPA ADAY] Diger Avrupa liglerinden {eu_cand_added} yuksek kaliteli saglam adayi Radara eklendi (0 ekstra kredi).")

    # 10c. RESMI KUPON TAMAMLAMA + DAR GUN MINIMUM 15 RADAR GARANTISI (0 ekstra API kredisi!):
    # 1) Resmi Saglam 1/2 kuponunda olup vitrin disi ligden gelen maclari da Radarda goster
    for off_fid, off_p in official_by_fid.items():
        if off_fid in radar_seen_fids:
            continue
        is_s1 = (off_p.get("coupon_type") == "safe1")
        r_off = dict(off_p)
        fx_pair = scanned_raw_fx.get(off_fid)
        if fx_pair:
            r_off["kickoff_ts"] = (fx_pair[0].get("fixture") or {}).get("timestamp") or 0
        r_off["status"] = "in_safe1" if is_s1 else "in_safe2"
        r_off["status_label"] = "✅ SAĞLAM 1'DE" if is_s1 else "✅ SAĞLAM 2'DE"
        r_off["filter_reason"] = "Sıkı piyasa ve kalite kriterlerini geçti"
        uefa_radar.append(r_off)
        radar_seen_fids.add(off_fid)

    # 1b) v11.5 KG Ozel kuponunda olup vitrin disi ligden gelen maclari (or. Suudi 1. Lig Damac) da Radara ekle!
    btts_by_fid = {bp["fixture_id"]: bp for bp in btts_picks if bp.get("fixture_id")}
    for bfid, bp in btts_by_fid.items():
        if bfid in radar_seen_fids:
            continue
        r_bt = dict(bp)
        fx_pair = scanned_raw_fx.get(bfid)
        if fx_pair:
            r_bt["kickoff_ts"] = (fx_pair[0].get("fixture") or {}).get("timestamp") or 0
        r_bt["coupon_type"] = "radar"
        r_bt["status"] = "radar_only"
        r_bt["status_label"] = "⚽ KG ÖZEL'DE"
        r_bt["filter_reason"] = "KG Var Özel (4'lü) kuponuna ayrıldı"
        uefa_radar.append(r_bt)
        radar_seen_fids.add(bfid)

    # 2) Radar 15 macin altindaysa, taranmis diger maclardan (once canli Iddaa oranli olanlar!) 15'e tamamla
    if len(uefa_radar) < MIN_RADAR_TARGET:
        extra_radar_pool = []
        for sfid, (sfx, spred) in scanned_raw_fx.items():
            if sfid in radar_seen_fids:
                continue
            if sfid in market_odds_cache:
                sm_odds, s_live = market_odds_cache[sfid]
            else:
                stm = sfx.get("teams") or {}
                sh_nm = (stm.get("home") or {}).get("name", "")
                sa_nm = (stm.get("away") or {}).get("name", "")
                sk_ts = (sfx.get("fixture") or {}).get("timestamp") or 0
                sm_odds = lookup_legal_odds_for_match(sh_nm, sa_nm, sk_ts, legal_bulten)
                s_live = len(sm_odds) > 0
                market_odds_cache[sfid] = (sm_odds, s_live)
            slid = (sfx.get("league") or {}).get("id")
            lg_prio = (
                TR_EU_TIER1_LEAGUES.get(slid)
                or TR_EU_TIER2_LEAGUES.get(slid)
                or LOW_DAY_BACKUP_LEAGUES.get(slid)
                or AMERICAS_APAC_EMERGENCY_LEAGUES.get(slid)
                or 65
            )
            extra_radar_pool.append((1 if s_live else 0, lg_prio, len(sm_odds), sfid, sfx, spred, sm_odds, s_live))

        extra_radar_pool.sort(key=lambda x: (x[0], x[1], x[2]), reverse=True)
        min_fill_added = 0
        for _, _, _, sfid, sfx, spred, sm_odds, s_live in extra_radar_pool:
            if len(uefa_radar) >= MIN_RADAR_TARGET:
                break
            s_reason = reject_reason_map.get(sfid) or (
                "Dar gün yedek lig taraması (Sağlam 1 kapalı, 5.000 simülasyon test radarı)"
                if (sfx.get("league") or {}).get("id") not in TR_EU_TIER1_LEAGUES
                else "Sıkı kupon kriterlerinin dışında kaldı"
            )
            tm_rx = sfx.get("teams") or {}
            rhx, rax, rinjx = _extract_injury_summary_counts(
                inj_resp_cache.get(sfid), (tm_rx.get("home") or {}).get("id"), (tm_rx.get("away") or {}).get("id")
            )
            r_extra = build_uefa_radar_entry(
                sfx, spred, sm_odds, s_live, s_reason, congested_map,
                rest_map=rest_map, standings_map=standings_map,
                pre_intel=pre_intel_map.get(sfid), inj_counts=(rhx, rax),
            )
            if r_extra is not None:
                if rinjx:
                    r_extra["injuries"] = rinjx
                uefa_radar.append(r_extra)
                radar_only_items.append(r_extra)
                radar_seen_fids.add(sfid)
                min_fill_added += 1
        if min_fill_added > 0:
            print(f"[DAR GUN RADAR] Radar en az {MIN_RADAR_TARGET} mac hedefine tamamlamak icin {min_fill_added} ek mac (5.000 simulasyon) eklendi -> Toplam Radar: {len(uefa_radar)}")

    # v11.5 Editor Masasi'ndan gecen Radar maclarina canli istihbarat, pivot ve spor yazari yorumunu isle!
    for r_item in radar_only_items:
        rfid = r_item.get("fixture_id")
        if rfid in radar_editor_map:
            rm_od = (market_odds_cache.get(rfid) or ({}, False))[0]
            apply_editor_verdict_to_radar_entry(r_item, radar_editor_map[rfid], rm_od)

    uefa_radar.sort(key=_kickoff_minutes)

    # Resmi kupon + KG Var ozel + sadece-radar maclarindan henuz editor yorumu olmayanlari Gemini ile zenginlestir
    polish_targets = all_picks + btts_extra_for_gemini + radar_only_items
    if polish_targets:
        maybe_polish_with_gemini(polish_targets, gemini_key)
    else:
        print("[PAS GUNU] Bugun siki piyasa ve kalite kriterlerini gecen mac yok; karne korunarak Pas bulteni yaziliyor.")

    # Ic gecici _editor_analysis anahtarini JSON'a yazmadan once temizle
    for grp_clean in (all_picks, btts_picks, uefa_radar):
        for obj_c in grp_clean:
            for k_tmp in ("_editor_analysis", "_sim_ctx", "_m_odds", "_radar_diag_ctx", "_r_top5_scores", "home_id", "away_id", "is_tier1", "is_volatile", "ban_safe1", "injury_checked"):
                obj_c.pop(k_tmp, None)

    # Resmi kuponda zaten KG Var olan macin Gemini yorumunu KG 4'lu kopyasina da aktar
    for bpick in btts_picks:
        off_same = official_by_fid.get(bpick["fixture_id"])
        if off_same and off_same.get("pick_key") == "btts_yes":
            bpick["analysis"] = off_same["analysis"]

    # Resmi kupon ve KG Ozel maclarinin Gemini tarafindan zenginlestirilen yorumunu radar kopyasina da aktar
    for r_entry in uefa_radar:
        rfid = r_entry["fixture_id"]
        if rfid in official_by_fid:
            r_entry["analysis"] = official_by_fid[rfid]["analysis"]
        elif rfid in btts_by_fid and r_entry.get("pick_key") == "btts_yes":
            r_entry["analysis"] = btts_by_fid[rfid]["analysis"]
        if r_entry["status"] in ("radar_only", "eu_candidate"):
            print(f"[RADAR  ] [{r_entry['league'][:12]:12s}] {r_entry['home']} - {r_entry['away']} ({r_entry['kickoff']}) | {r_entry['pick']} @{r_entry['odds']} ({r_entry['odds_source']}) | %{r_entry['confidence']} | Sebep: {r_entry['filter_reason']}")

    safe1_total_odds = calc_total_odds(safe1_picks)
    safe2_total_odds = calc_total_odds(safe2_picks)
    btts_total_odds = calc_total_odds(btts_picks)
    odds_tag = "Canlı İddaa • TR/Avrupa" if live_matched_count > 0 else "Yasal Oran • TR/Avrupa"

    s1_sub = (
        f"{s1_window} • En yüksek kalite, piyasa ve kadro uzlaşılı seçimler" if s1_window
        else "Bugün sıkı kriterleri geçen ana seçim yok (Pas)"
    )
    s2_sub = (
        f"{s2_window} • Alternatif yüksek güvenli sağlam seçimler" if s2_window
        else "Bugün ikinci kupon için yeterli kaliteli maç yok (Pas)"
    )
    btts_sub = (
        f"{btts_window} • 1.32–1.85 yasal oran bandında en güçlü KG Var seçimleri" if btts_window
        else "Bugün sıkı KG Var kriterlerini geçen maç yok (Pas)"
    )

    # 11. TOPLULUK YORUMCU BULTENI (all_matches — SADECE GERCEK CANLI IDDAA/NESINE ORANLI MACLAR, 0 ekstra kredi!)
    all_matches_export = []
    seen_export_fids = set()
    allowed_comm_lids = set(TR_EU_TIER1_LEAGUES.keys()) | set(TR_EU_TIER2_LEAGUES.keys()) | set(MAJOR_DOMESTIC_CUPS) | set(LOW_DAY_BACKUP_LEAGUES.keys()) | set(AMERICAS_APAC_EMERGENCY_LEAGUES.keys())

    # Once taranan maclari, ardindan gunun diger tum baslamamis TR/Avrupa/Kupa fiksturlerini tarayarak
    # canli Iddaa/Nesine orani eslesen tum maclari tek seferde bultene ekle (0 ekstra API-Football kredisi!)
    candidate_fx_for_comm = [fx for fx, _ in scanned_raw_fx.values()] + [
        fx for fx in upcoming
        if (fx.get("league") or {}).get("id") in allowed_comm_lids or is_european_domestic_cup(fx)
    ]

    for fx in candidate_fx_for_comm:
        fx_info = fx.get("fixture") or {}
        fid = fx_info.get("id")
        if not fid or fid in seen_export_fids:
            continue
        lg_info = fx.get("league") or {}
        tm_info = fx.get("teams") or {}
        h_nm = (tm_info.get("home") or {}).get("name", "Ev Sahibi")
        a_nm = (tm_info.get("away") or {}).get("name", "Deplasman")
        lg_nm = lg_info.get("name", "Lig")
        ctry = lg_info.get("country", "")
        k_iso = fx_info.get("date") or ""
        k_ts = fx_info.get("timestamp") or 0
        k_time = "--:--"
        try:
            dt_m = datetime.fromisoformat(k_iso.replace("Z", "+00:00")).astimezone(TR_TZ)
            k_time = dt_m.strftime("%H:%M")
            if not k_ts:
                k_ts = int(dt_m.timestamp())
        except Exception:
            pass

        if fid in market_odds_cache and market_odds_cache[fid][0]:
            m_od, _ = market_odds_cache[fid]
        else:
            m_od = lookup_legal_odds_for_match(h_nm, a_nm, k_ts, legal_bulten)

        full_od, live_keys = complete_live_community_odds(m_od)
        if not full_od:
            continue
        seen_export_fids.add(fid)
        all_matches_export.append({
            "fixture_id": fid,
            "league_id": lg_info.get("id"),
            "league": f"{lg_nm}" + (f" ({ctry})" if ctry and ctry != "World" else ""),
            "kickoff": k_time,
            "kickoff_ts": k_ts,
            "home": h_nm,
            "away": a_nm,
            "odds": full_od,
            "live_odds_keys": live_keys,
        })
    all_matches_export.sort(key=lambda x: (x.get("kickoff_ts") or 0, x.get("fixture_id") or 0))
    print(f"[TOPLULUK BULTEN] {len(all_matches_export)} mac %100 canli Iddaa/Nesine oranlariyla disari aktarildi.")

    # Ayrica resmi kuponlar & KG4 & Radar icinde kickoff_ts'yi koru (frontend saat kilidi icin)
    # Not: gecici silme dongusunde kickoff_ts silinmisti, all_matches uzerinden tamamlanir.

    output = {
        "date": today_iso,
        "updated_at": now_tr.strftime("%d.%m.%Y %H:%M"),
        "mode": "dual_safe",
        "engine": (
            f"2×(3–4) Sağlam + KG4 Editör & İstihbarat Motoru v11.6 ({odds_tag} | {scanned_actual} Maç / {len(scanned_leagues)} Lig)"
            + (
                f" + Önce İstihbarat & Editör ({_GEMINI_STATE['active_model']}"
                + (" • Canlı Haber" if (_GEMINI_STATE["rss_news_matches"] > 0 or _GEMINI_STATE["web_grounded"]) else "")
                + ")"
                if _GEMINI_STATE["succeeded"] and _GEMINI_STATE["active_model"] else ""
            )
        ),
        "scanned_matches": scanned_actual,
        "scorecard": scorecard,
        "scorecard_history": scorecard_history,
        "coupons": {
            "safe": {
                "title": "SAĞLAM 1",
                "subtitle": s1_sub,
                "total_odds": safe1_total_odds,
                "picks": safe1_picks,
            },
            "value": {
                "title": "SAĞLAM 2",
                "subtitle": s2_sub,
                "total_odds": safe2_total_odds,
                "picks": safe2_picks,
            },
            "btts": {
                "title": "KG VAR ÖZEL",
                "subtitle": btts_sub,
                "total_odds": btts_total_odds,
                "picks": btts_picks,
            },
        },
        "btts_picks": btts_picks,
        "uefa_radar": uefa_radar,
        "all_matches": all_matches_export,
        "picks": all_picks,
    }

    # Dar kotada (or. ayni gun 2. kez manuel calistirildiginda) sabahin tam bultenini ezme korumasi:
    if os.path.exists(out_path) and scanned_actual < 32:
        try:
            with open(out_path, "r", encoding="utf-8") as f_prev:
                prev_doc = json.load(f_prev)
            if (
                prev_doc.get("date") == today_iso
                and int(prev_doc.get("scanned_matches") or 0) >= scanned_actual + 10
                and len(prev_doc.get("picks") or []) > len(all_picks)
            ):
                if all_matches_export:
                    prev_doc["all_matches"] = all_matches_export
                    prev_doc["updated_at"] = now_tr.strftime("%d.%m.%Y %H:%M")
                    with open(out_path, "w", encoding="utf-8") as f_m:
                        json.dump(prev_doc, f_m, ensure_ascii=False, indent=2)
                    print(
                        f"[KOTA KORUMA + BULTEN] Sabahki tam kuponlar korundu; {len(all_matches_export)} macin canli Iddaa/Nesine oranlari (all_matches) guncellendi."
                    )
                else:
                    print(
                        f"[KOTA KORUMA] Gunluk API hakki daraldigi icin sadece {scanned_actual} mac taranabildi. Sabahki tam bulten korundu."
                    )
                return
        except Exception:
            pass

    os.makedirs("data", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(output, f, ensure_ascii=False, indent=2)

    print(
        f"[TAMAMLANDI] Saglam 1: {len(safe1_picks)} mac (@{safe1_total_odds}) | "
        f"Saglam 2: {len(safe2_picks)} mac (@{safe2_total_odds}) | "
        f"KG4 Ozel: {len(btts_picks)} mac (@{btts_total_odds}) | "
        f"Lig & Avrupa Radari: {len(uefa_radar)} mac | "
        f"Harcanan API: {API_QUOTA['used_this_run']} | Kalan: {API_QUOTA['remaining']}"
    )


if __name__ == "__main__":
    run_pipeline()
