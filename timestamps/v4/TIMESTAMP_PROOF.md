# Cryptographic Timestamp Proof — paper_kolountzakis-lev-level-zero-tilings (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_kolountzakis-lev-level-zero-tilings (v4)`
- **Proof Package Generated:** `2026-12-22 17:04:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `ab9a6e342ea8b218dca2c2ba41f3ee3029eccf63677db4c588d841b2429b878a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 17:04:29 UTC** (signed by DigiCert, serial `0xB4AD2B2FFE1ED65F183C10AD5D2734EB`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 17:04 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v4.pdf` | 657,959 | `5ded2b8d9d732782c4fbac7acf880d95faa00aa65a32feb7213c2c9d16c1648e` |
| `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v4.tex` | 142,454 | `73070099fbe31d8e5b9e6e192e93ddbf684e0838e737144661cacb454b7a783c` |
| `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v4_source.zip` | 42,818 | `03d360f237a8941e1ff57feda80c36ace3b0c5ffb24d835bb83b1cd973453173` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `ab9a6e342ea8b218dca2c2ba41f3ee3029eccf63677db4c588d841b2429b878a`) at **`2026-12-22 17:04:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v4.pdf.tsr` certifies `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v4.pdf` (SHA-256 `5ded2b8d9d732782c4fbac7acf880d95faa00aa65a32feb7213c2c9d16c1648e`) at **`2026-12-22 17:04:29 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `ab9a6e342ea8b218dca2c2ba41f3ee3029eccf63677db4c588d841b2429b878a`) — **Pending Bitcoin confirmation — submitted 2026-12-22 17:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v4.pdf.ots` certifies `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v4.pdf` (SHA-256 `5ded2b8d9d732782c4fbac7acf880d95faa00aa65a32feb7213c2c9d16c1648e`) — **Pending Bitcoin confirmation — submitted 2026-12-22 17:04 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25535996
- **GitHub:** https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25535996`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_kolountzakis-lev-level-zero-tilings (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v4.pdf` and `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
