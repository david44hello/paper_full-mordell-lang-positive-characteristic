# Cryptographic Timestamp Proof — paper_full-mordell-lang-positive-characteristic (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_full-mordell-lang-positive-characteristic (v3)`
- **Proof Package Generated:** `2026-12-29 20:26:44 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4b2fa0b3e8e11569ef0c8e81ab509cad0106308894cf76b1c4c60591eed28494`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 20:26:38 UTC** (signed by DigiCert, serial `0xA80C7D9048FAE101795581E6A1ECEBED`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 20:26 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `full_mordell_lang_v3.pdf` | 658,561 | `ce78ad2891782b2ac8e95240d834a6ed50332d10f9b1638bb5c03039938a8496` |
| `full_mordell_lang_v3.tex` | 90,168 | `b7c246ac717979d78576fc5412b89b525c6a60a8014882feff77788669d29481` |
| `full_mordell_lang_v3_source.zip` | 100,363 | `5c9a67059b577a7b0a7849af89c011b98e0c99eba47ce939e521a7f7e1fac2d9` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4b2fa0b3e8e11569ef0c8e81ab509cad0106308894cf76b1c4c60591eed28494`) at **`2026-12-29 20:26:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `full_mordell_lang_v3.pdf.tsr` certifies `full_mordell_lang_v3.pdf` (SHA-256 `ce78ad2891782b2ac8e95240d834a6ed50332d10f9b1638bb5c03039938a8496`) at **`2026-12-29 20:26:38 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4b2fa0b3e8e11569ef0c8e81ab509cad0106308894cf76b1c4c60591eed28494`) — **Pending Bitcoin confirmation — submitted 2026-12-29 20:26 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `full_mordell_lang_v3.pdf.ots` certifies `full_mordell_lang_v3.pdf` (SHA-256 `ce78ad2891782b2ac8e95240d834a6ed50332d10f9b1638bb5c03039938a8496`) — **Pending Bitcoin confirmation — submitted 2026-12-29 20:26 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25767970
- **GitHub:** https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25767970`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_full-mordell-lang-positive-characteristic (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `full_mordell_lang_v3.pdf` and `full_mordell_lang_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
