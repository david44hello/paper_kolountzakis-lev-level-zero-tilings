# Cryptographic Timestamp Proof — paper_kolountzakis-lev-level-zero-tilings (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_kolountzakis-lev-level-zero-tilings (v5)`
- **Proof Package Generated:** `2026-12-23 02:33:16 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5a83a9828c2383a7b3c421a41c3150234ac200dae5e2ba98c6939153a1c23477`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:33:10 UTC** (signed by DigiCert, serial `0x161ED1304B1885BAF5934A444159EDA6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:33 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5_frozen.pdf` | 657,886 | `2fad73bc06c7300631a787e473e61f0fb17eaa57bec774cfd013d18c75b6aa59` |
| `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5.tex` | 142,672 | `a103ab31abb8bec745ffe873e5eb593c3bfb73752d40d6ebf9b29204da1a1f7b` |
| `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5_source.zip` | 42,849 | `1e298ac5879a17accf88be184e62bd6c99a733134412cf1a35d4e111b4ee2c70` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5a83a9828c2383a7b3c421a41c3150234ac200dae5e2ba98c6939153a1c23477`) at **`2026-12-23 02:33:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5_frozen.pdf.tsr` certifies `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5_frozen.pdf` (SHA-256 `2fad73bc06c7300631a787e473e61f0fb17eaa57bec774cfd013d18c75b6aa59`) at **`2026-12-23 02:33:10 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5a83a9828c2383a7b3c421a41c3150234ac200dae5e2ba98c6939153a1c23477`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5_frozen.pdf.ots` certifies `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5_frozen.pdf` (SHA-256 `2fad73bc06c7300631a787e473e61f0fb17eaa57bec774cfd013d18c75b6aa59`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:33 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549397
- **GitHub:** https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549397`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_kolountzakis-lev-level-zero-tilings`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_kolountzakis-lev-level-zero-tilings (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5_frozen.pdf` and `Goel_Kolountzakis_Lev_Level_Zero_Tilings_v5_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
