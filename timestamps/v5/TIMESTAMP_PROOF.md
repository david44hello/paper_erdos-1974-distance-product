# Cryptographic Timestamp Proof — paper_erdos-1974-distance-product (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_erdos-1974-distance-product (v5)`
- **Proof Package Generated:** `2026-12-23 02:28:17 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e4415d5fffa607365cd1e9cc9f22f4dddcfe2f206e35920320d452391eb4ba0a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:28:11 UTC** (signed by DigiCert, serial `0xFCCFACBECA9DBCCA4890CB990CCB9A0C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:28 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Erdos_1974_maximum_volume_v5_frozen.pdf` | 634,412 | `9b9c9c7c4ff884c01694cb99e1da79044d2a88d8e6bf62cc20a1a94fe89ce782` |
| `Goel_Erdos_1974_maximum_volume_v5.tex` | 29,103 | `12345316203186fc67d3cdba3f4fe6ae94ebaa16fe6e4f84fa13fcdac524f93c` |
| `Goel_Erdos_1974_maximum_volume_v5_source.zip` | 198,099 | `f975ff5dce4b6006ed18e9834599d1e3861ab5030732cbc786ebf217017ee9b2` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e4415d5fffa607365cd1e9cc9f22f4dddcfe2f206e35920320d452391eb4ba0a`) at **`2026-12-23 02:28:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Erdos_1974_maximum_volume_v5_frozen.pdf.tsr` certifies `Goel_Erdos_1974_maximum_volume_v5_frozen.pdf` (SHA-256 `9b9c9c7c4ff884c01694cb99e1da79044d2a88d8e6bf62cc20a1a94fe89ce782`) at **`2026-12-23 02:28:11 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e4415d5fffa607365cd1e9cc9f22f4dddcfe2f206e35920320d452391eb4ba0a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:28 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Erdos_1974_maximum_volume_v5_frozen.pdf.ots` certifies `Goel_Erdos_1974_maximum_volume_v5_frozen.pdf` (SHA-256 `9b9c9c7c4ff884c01694cb99e1da79044d2a88d8e6bf62cc20a1a94fe89ce782`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:28 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549381
- **GitHub:** https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549381`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_erdos-1974-distance-product`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Erdos_1974_maximum_volume_v5_frozen.pdf` and `Goel_Erdos_1974_maximum_volume_v5_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
