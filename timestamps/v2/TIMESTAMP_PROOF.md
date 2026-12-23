# Cryptographic Timestamp Proof — paper_full-mordell-lang-positive-characteristic (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_full-mordell-lang-positive-characteristic (v2)`
- **Proof Package Generated:** `2026-12-23 05:27:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `0c4d056ca9f9e485de3cfe64685546b61f584495154880df428be87defa6e50a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 05:27:28 UTC** (signed by DigiCert, serial `0x67ACA44CDBA3A5D2D2565A3DC7CC7304`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 05:27 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `full_mordell_lang_v2_frozen.pdf` | 660,753 | `c54b7fe34531f4eb815199a74dd66c8f429f774bf26c25088e6e531d7eb2f00e` |
| `full_mordell_lang_v2.tex` | 90,872 | `5cc1e8f2897d9e498c0c1c62a9a450e0379c69695af036857ea3beac69b32702` |
| `full_mordell_lang_v2_source.zip` | 100,696 | `a5a778e0f24a74dcc9bd78e23f043e3466cf229a52a20e50dcf7fc3cdefa5715` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `0c4d056ca9f9e485de3cfe64685546b61f584495154880df428be87defa6e50a`) at **`2026-12-23 05:27:28 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `full_mordell_lang_v2_frozen.pdf.tsr` certifies `full_mordell_lang_v2_frozen.pdf` (SHA-256 `c54b7fe34531f4eb815199a74dd66c8f429f774bf26c25088e6e531d7eb2f00e`) at **`2026-12-23 05:27:28 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `0c4d056ca9f9e485de3cfe64685546b61f584495154880df428be87defa6e50a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:27 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `full_mordell_lang_v2_frozen.pdf.ots` certifies `full_mordell_lang_v2_frozen.pdf` (SHA-256 `c54b7fe34531f4eb815199a74dd66c8f429f774bf26c25088e6e531d7eb2f00e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 05:27 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25552944
- **GitHub:** https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25552944`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_full-mordell-lang-positive-characteristic`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `full_mordell_lang_v2_frozen.pdf` and `full_mordell_lang_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
