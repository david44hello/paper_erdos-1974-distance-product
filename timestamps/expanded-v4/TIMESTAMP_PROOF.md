# Cryptographic Timestamp Proof — paper_erdos-1974-distance-product (expanded-v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_erdos-1974-distance-product (expanded-v4)`
- **Proof Package Generated:** `2026-12-23 03:10:46 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `4e684d4ce9c5e74b70db8d349524c374b23ec8ed6dd4331cc87c3bba33e8d001`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:10:45 UTC** (signed by DigiCert, serial `0x8549753C18D62FB3E97A9468EF4EC26C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Erdos_1974_volume_expanded_v4.pdf` | 741,832 | `d837c5facd9a7afe29173a1b49005ae89c880ceb96333cd517cdddcd5610e3d0` |
| `Goel_Erdos_1974_volume_expanded_v4.tex` | 30,073 | `db4625c4509478a75364c7ea9627c818c540d7a7605bdb14ebfcd77e27ac6e37` |
| `Goel_Erdos_1974_volume_expanded_v4_source.zip` | 207,958 | `b7dba5bac11256e80d896a08fe1801e57bfcd58f49d9f5f86d180386b80d40fb` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `4e684d4ce9c5e74b70db8d349524c374b23ec8ed6dd4331cc87c3bba33e8d001`) at **`2026-12-23 03:10:45 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Erdos_1974_volume_expanded_v4.pdf.tsr` certifies `Goel_Erdos_1974_volume_expanded_v4.pdf` (SHA-256 `d837c5facd9a7afe29173a1b49005ae89c880ceb96333cd517cdddcd5610e3d0`) at **`2026-12-23 03:10:45 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `4e684d4ce9c5e74b70db8d349524c374b23ec8ed6dd4331cc87c3bba33e8d001`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Erdos_1974_volume_expanded_v4.pdf.ots` certifies `Goel_Erdos_1974_volume_expanded_v4.pdf` (SHA-256 `d837c5facd9a7afe29173a1b49005ae89c880ceb96333cd517cdddcd5610e3d0`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25549694
- **GitHub:** https://github.com/david44hello/paper_erdos-1974-distance-product/tree/expanded-v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25549694`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_erdos-1974-distance-product/tree/expanded-v4`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_erdos-1974-distance-product`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Erdos_1974_volume_expanded_v4.pdf` and `Goel_Erdos_1974_volume_expanded_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
