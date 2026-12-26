# Cryptographic Timestamp Proof — paper_hilbert-tenth-problem-function-fields-char-p (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hilbert-tenth-problem-function-fields-char-p (v5)`
- **Proof Package Generated:** `2026-12-26 23:40:23 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `837ddde4ae7063f79e226b83a4056df38ff53de7729f2e84f1c6c30b41351fbb`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 23:40:22 UTC** (signed by DigiCert, serial `0x5E8D1632D3ABE89CA4B22568FAF1CDBC`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 23:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `hilbert_tenth_problem_function_fields_char_p_v5.pdf` | 604,567 | `cd6294103202a1a123348bf446b9abfdce39e47e80aa3c57d8931c71badb614d` |
| `hilbert_tenth_problem_function_fields_char_p_v5.tex` | 82,138 | `1164435ef4460e42cf137a9fb4e84563e7e97d1bcbb3253b7b81cf452266d013` |
| `hilbert_tenth_problem_function_fields_char_p_v5_source.zip` | 29,720 | `84c3c806e10488f2cef2e4e58e6bd76a8b66bd1b51bf64376b9d97cbaa05ae01` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `837ddde4ae7063f79e226b83a4056df38ff53de7729f2e84f1c6c30b41351fbb`) at **`2026-12-26 23:40:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `hilbert_tenth_problem_function_fields_char_p_v5.pdf.tsr` certifies `hilbert_tenth_problem_function_fields_char_p_v5.pdf` (SHA-256 `cd6294103202a1a123348bf446b9abfdce39e47e80aa3c57d8931c71badb614d`) at **`2026-12-26 23:40:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `837ddde4ae7063f79e226b83a4056df38ff53de7729f2e84f1c6c30b41351fbb`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `hilbert_tenth_problem_function_fields_char_p_v5.pdf.ots` certifies `hilbert_tenth_problem_function_fields_char_p_v5.pdf` (SHA-256 `cd6294103202a1a123348bf446b9abfdce39e47e80aa3c57d8931c71badb614d`) — **Pending Bitcoin confirmation — submitted 2026-12-26 23:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25670541
- **GitHub:** https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25670541`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/tree/v5`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `hilbert_tenth_problem_function_fields_char_p_v5.pdf` and `hilbert_tenth_problem_function_fields_char_p_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
