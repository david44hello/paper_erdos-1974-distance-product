# Cryptographic Timestamp Proof — paper_erdos-1974-distance-product (v7)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_erdos-1974-distance-product (v7)`
- **Proof Package Generated:** `2026-12-24 19:05:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `12e3494a117b877c24b67602a2028d16da349a2a265804a42fb43da48c13a1e0`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 19:05:20 UTC** (signed by DigiCert, serial `0xF5B0824A4F6A290A3563D26E1E290D1F`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 19:05 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Erdos_1974_maximum_volume_v7.pdf` | 728,697 | `fca7b1b82437314a6d7a0320607f9f9596986071225363aaebdbc4d2c0987fba` |
| `Goel_Erdos_1974_maximum_volume_v7.tex` | 50,284 | `eebd826a13e745d3587fabb846cc876c50cb434014c730dcdad95e88fffa580b` |
| `Goel_Erdos_1974_maximum_volume_v7_source.zip` | 315,935 | `4e023d9acfe05adbe29025ef91ab60d719f83641f20ac93b20959d6b20b24248` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `12e3494a117b877c24b67602a2028d16da349a2a265804a42fb43da48c13a1e0`) at **`2026-12-24 19:05:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Erdos_1974_maximum_volume_v7.pdf.tsr` certifies `Goel_Erdos_1974_maximum_volume_v7.pdf` (SHA-256 `fca7b1b82437314a6d7a0320607f9f9596986071225363aaebdbc4d2c0987fba`) at **`2026-12-24 19:05:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `12e3494a117b877c24b67602a2028d16da349a2a265804a42fb43da48c13a1e0`) — **Pending Bitcoin confirmation — submitted 2026-12-24 19:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Erdos_1974_maximum_volume_v7.pdf.ots` certifies `Goel_Erdos_1974_maximum_volume_v7.pdf` (SHA-256 `fca7b1b82437314a6d7a0320607f9f9596986071225363aaebdbc4d2c0987fba`) — **Pending Bitcoin confirmation — submitted 2026-12-24 19:05 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25610588
- **GitHub:** https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v7
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25610588`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_erdos-1974-distance-product/tree/v7`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_erdos-1974-distance-product`): `unavailable` (Best-effort ping did not complete within 6s (URLError: <urlopen error timed out>))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Erdos_1974_maximum_volume_v7.pdf` and `Goel_Erdos_1974_maximum_volume_v7.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
