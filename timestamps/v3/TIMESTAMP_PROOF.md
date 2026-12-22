# Cryptographic Timestamp Proof — paper_minimal-apolar-regularity (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_minimal-apolar-regularity (v3)`
- **Proof Package Generated:** `2026-12-22 15:44:32 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `6fcf6a550f6cb6fefd047dfefe289b87549950a324876969c49b4c951ef513ad`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 15:44:26 UTC** (signed by DigiCert, serial `0x760B322834F6CAFC5D14FD257256F7F1`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 15:44 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `minimal_apolar_regularity_v3.pdf` | 738,098 | `5369aab0aa18f6698b6fc28304e0f1199a7608925666e03cc413e86778776d0c` |
| `minimal_apolar_regularity_v3.tex` | 114,328 | `017dee1c00421423646bcf5e0207793df9456af6fa1649e64bb8033fcda01cf8` |
| `minimal_apolar_regularity_v3_source.zip` | 34,547 | `4519365aa323d6e505ecc1c0fdf71b8cb346e7743c1e098e1635b55728ef4d1e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `6fcf6a550f6cb6fefd047dfefe289b87549950a324876969c49b4c951ef513ad`) at **`2026-12-22 15:44:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `minimal_apolar_regularity_v3.pdf.tsr` certifies `minimal_apolar_regularity_v3.pdf` (SHA-256 `5369aab0aa18f6698b6fc28304e0f1199a7608925666e03cc413e86778776d0c`) at **`2026-12-22 15:44:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `6fcf6a550f6cb6fefd047dfefe289b87549950a324876969c49b4c951ef513ad`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `minimal_apolar_regularity_v3.pdf.ots` certifies `minimal_apolar_regularity_v3.pdf` (SHA-256 `5369aab0aa18f6698b6fc28304e0f1199a7608925666e03cc413e86778776d0c`) — **Pending Bitcoin confirmation — submitted 2026-12-22 15:44 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25531200
- **GitHub:** https://github.com/david44hello/paper_minimal-apolar-regularity/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25531200`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_minimal-apolar-regularity/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_minimal-apolar-regularity`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `minimal_apolar_regularity_v3.pdf` and `minimal_apolar_regularity_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
