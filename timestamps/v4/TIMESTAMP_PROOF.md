# Cryptographic Timestamp Proof — paper_erdos-1974-distance-product (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_erdos-1974-distance-product (v4)`
- **Proof Package Generated:** `2026-12-22 16:09:07 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `d87afe8e2303e089a9809616605804356996672c70d917c6e4cf7365917e5af6`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-22 16:09:00 UTC** (signed by DigiCert, serial `0x0585AF4A9BBBC78216EA7FE8C14775BA`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-22 16:09 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Erdos_1974_maximum_volume_v4.pdf` | 634,006 | `ef40449e8f2fe8d0d8df69800541799f43d06649c11ae1d937520456a91762a1` |
| `Goel_Erdos_1974_maximum_volume_v4.tex` | 28,893 | `24479ec2c2fec7564be09fbc6aa44f5275cf4aeebdf5426d812cc633a67fbfbf` |
| `Goel_Erdos_1974_maximum_volume_v4_source.zip` | 198,067 | `3fe6e202ade8926743a47c680d0d934b4c96f92a34e9b1f4de5f6dd152b6c77b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `d87afe8e2303e089a9809616605804356996672c70d917c6e4cf7365917e5af6`) at **`2026-12-22 16:09:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Erdos_1974_maximum_volume_v4.pdf.tsr` certifies `Goel_Erdos_1974_maximum_volume_v4.pdf` (SHA-256 `ef40449e8f2fe8d0d8df69800541799f43d06649c11ae1d937520456a91762a1`) at **`2026-12-22 16:09:00 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `d87afe8e2303e089a9809616605804356996672c70d917c6e4cf7365917e5af6`) — **Pending Bitcoin confirmation — submitted 2026-12-22 16:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Erdos_1974_maximum_volume_v4.pdf.ots` certifies `Goel_Erdos_1974_maximum_volume_v4.pdf` (SHA-256 `ef40449e8f2fe8d0d8df69800541799f43d06649c11ae1d937520456a91762a1`) — **Pending Bitcoin confirmation — submitted 2026-12-22 16:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25533772
- **GitHub:** https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25533772`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_erdos-1974-distance-product`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_erdos-1974-distance-product (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Erdos_1974_maximum_volume_v4.pdf` and `Goel_Erdos_1974_maximum_volume_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
