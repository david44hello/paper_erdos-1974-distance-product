# Cryptographic Timestamp Proof — paper_erdos-1974-distance-product (expanded-v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_erdos-1974-distance-product (expanded-v3)`
- **Proof Package Generated:** `2026-12-22 20:49:56 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `8a4de853a33bcee59d2edef29a1ee53ff0fea4995ba0f1104ecd082a2406b824`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 20:49:55 UTC** (signed by DigiCert, serial `0x998C05DE1F39A598F1F2C1CE001256A6`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Erdos_1974_volume_expanded_v3.pdf` | 741,720 | `05762f84aa3418588afdc3a0d917b67f6ff07e9ca4352f8160bb34a7e977ab03` |
| `Goel_Erdos_1974_volume_expanded_v3.tex` | 29,824 | `1572d7ac9f3164833b0b0e7e508be9a4fc25930e787e164fad816c113bbc1a01` |
| `Goel_Erdos_1974_volume_expanded_v3_source.zip` | 207,911 | `5ceb3cbca574fe09c9800f312fc48f5734f69747b5cbb9b9fc0dbb9eb2efe36a` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `8a4de853a33bcee59d2edef29a1ee53ff0fea4995ba0f1104ecd082a2406b824`) at **`2026-12-22 20:49:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Erdos_1974_volume_expanded_v3.pdf.tsr` certifies `Goel_Erdos_1974_volume_expanded_v3.pdf` (SHA-256 `05762f84aa3418588afdc3a0d917b67f6ff07e9ca4352f8160bb34a7e977ab03`) at **`2026-12-22 20:49:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `8a4de853a33bcee59d2edef29a1ee53ff0fea4995ba0f1104ecd082a2406b824`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Erdos_1974_volume_expanded_v3.pdf.ots` certifies `Goel_Erdos_1974_volume_expanded_v3.pdf` (SHA-256 `05762f84aa3418588afdc3a0d917b67f6ff07e9ca4352f8160bb34a7e977ab03`) — **Pending Bitcoin confirmation — submitted 2026-12-22 20:49 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25542673
- **GitHub:** https://github.com/david44hello/paper_erdos-1974-distance-product/tree/expanded-v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25542673`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_erdos-1974-distance-product/tree/expanded-v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_erdos-1974-distance-product`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_erdos-1974-distance-product (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Erdos_1974_volume_expanded_v3.pdf` and `Goel_Erdos_1974_volume_expanded_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
