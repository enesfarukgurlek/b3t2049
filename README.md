# KUPON-2049 // Otomatik Gunluk 3 Mac Analiz Botu

Bu depo, her sabah Turkiye saati ile 10:00'da API-Football v3 uzerinden gunun maclarini tarar;
form, ev/deplasman gol ortalamalari, H2H, Poisson xG ve sakatlik verilerini analiz ederek
en yuksek guven skorlu 3 maci `data/gunun-maclari.json` dosyasina yazar.

## Kurulum (5 Dakika)
1. https://dashboard.api-football.com adresinden ucretsiz hesap ac ve API anahtarini kopyala.
2. GitHub'da yeni bir **Public** depo olustur (or. `kupon-2049-bot`) ve bu klasordeki tum dosyalari (`.github` klasoru dahil) yukle.
3. GitHub deposunda **Settings -> Secrets and variables -> Actions -> New repository secret** yolunu izle:
   - Name: `API_FOOTBALL_KEY`
   - Secret: Kopyaladigin API-Football anahtari
   - *(Opsiyonel)* Yapay zeka yorumlari icin `GEMINI_API_KEY` de ekleyebilirsin.
4. **Actions** sekmesine gir -> **KUPON-2049 Gunluk 3 Mac Analizi** -> **Run workflow** butonuna bas.
5. KUPON-2049 uygulamasinda `Bulten` veya `Terminal` kismindan GitHub adresini (`kullanici_adin/kupon-2049-bot`) gir.
