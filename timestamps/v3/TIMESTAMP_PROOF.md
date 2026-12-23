# Cryptographic Timestamp Proof — paper_hilbert-tenth-problem-function-fields-char-p (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hilbert-tenth-problem-function-fields-char-p (v3)`
- **Proof Package Generated:** `2026-12-23 02:21:35 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `a73c94dab1392c45e3371f7f33cfd3a26a9a807728c338e62f5680c3b68b65b3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 02:21:32 UTC** (signed by DigiCert, serial `0x0123D6B93284183FE0A970EA90B40AB8`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 02:21 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `hilbert_tenth_problem_function_fields_char_p_v3.pdf` | 484,844 | `9ac9d652767745e2823c3c8388fee445ed4dd4556df6e834a393e933f3b409f6` |
| `hilbert_tenth_problem_function_fields_char_p_v3_source.zip` | 24,650 | `2584e92914cba60e271e86c93c9e42d7eb232fa99d937f4eea539bc8f039036f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `a73c94dab1392c45e3371f7f33cfd3a26a9a807728c338e62f5680c3b68b65b3`) at **`2026-12-23 02:21:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `hilbert_tenth_problem_function_fields_char_p_v3.pdf.tsr` certifies `hilbert_tenth_problem_function_fields_char_p_v3.pdf` (SHA-256 `9ac9d652767745e2823c3c8388fee445ed4dd4556df6e834a393e933f3b409f6`) at **`2026-12-23 02:21:32 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `a73c94dab1392c45e3371f7f33cfd3a26a9a807728c338e62f5680c3b68b65b3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `hilbert_tenth_problem_function_fields_char_p_v3.pdf.ots` certifies `hilbert_tenth_problem_function_fields_char_p_v3.pdf` (SHA-256 `9ac9d652767745e2823c3c8388fee445ed4dd4556df6e834a393e933f3b409f6`) — **Pending Bitcoin confirmation — submitted 2026-12-23 02:21 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25453252
- **GitHub:** https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/releases/tag/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25453252`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/releases/tag/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `hilbert_tenth_problem_function_fields_char_p_v3.pdf` and `hilbert_tenth_problem_function_fields_char_p_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
