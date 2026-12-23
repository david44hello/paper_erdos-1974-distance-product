# Cryptographic Timestamp Proof — paper_erdos-1974-distance-product (v6)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_erdos-1974-distance-product (v6)`
- **Proof Package Generated:** `2026-12-23 22:30:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `c91654e6da1112b8ced8a1fadfab00aa3af89a14d36be9e654f7d8e9ae02291d`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 22:30:17 UTC** (signed by DigiCert, serial `0xEBA9BBC92EFB9C4BE6C275896499907D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 22:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Erdos_1974_maximum_volume_v6.pdf` | 752,136 | `1811d6e74539a4525f8ec3720321ae4851881db4b86bc9d818c3c4e140489c33` |
| `Goel_Erdos_1974_maximum_volume_v6.tex` | 50,829 | `d7cf56e690d739fdbd959fc946af0c48e46e248a1c614fe7877abdf08dff4a5f` |
| `Goel_Erdos_1974_maximum_volume_v6_source.zip` | 316,157 | `6090c658c951b2e79cdb3b354a80219edb73ef03f3c186ef800881765c92c9ae` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `c91654e6da1112b8ced8a1fadfab00aa3af89a14d36be9e654f7d8e9ae02291d`) at **`2026-12-23 22:30:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Erdos_1974_maximum_volume_v6.pdf.tsr` certifies `Goel_Erdos_1974_maximum_volume_v6.pdf` (SHA-256 `1811d6e74539a4525f8ec3720321ae4851881db4b86bc9d818c3c4e140489c33`) at **`2026-12-23 22:30:17 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `c91654e6da1112b8ced8a1fadfab00aa3af89a14d36be9e654f7d8e9ae02291d`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Erdos_1974_maximum_volume_v6.pdf.ots` certifies `Goel_Erdos_1974_maximum_volume_v6.pdf` (SHA-256 `1811d6e74539a4525f8ec3720321ae4851881db4b86bc9d818c3c4e140489c33`) — **Pending Bitcoin confirmation — submitted 2026-12-23 22:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25582542
- **GitHub:** https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v6
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25582542`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v6`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_erdos-1974-distance-product`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_erdos-1974-distance-product (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Erdos_1974_maximum_volume_v6.pdf` and `Goel_Erdos_1974_maximum_volume_v6.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
