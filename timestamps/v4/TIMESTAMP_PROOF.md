# Cryptographic Timestamp Proof — paper_hilbert-tenth-problem-function-fields-char-p (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hilbert-tenth-problem-function-fields-char-p (v4)`
- **Proof Package Generated:** `2026-12-26 05:55:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `50f07ac740fcc9ab5a2c2ee6016e7202b0c6bbee43a8a4ceb503530095f9042b`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 05:55:21 UTC** (signed by DigiCert, serial `0x434BCB5F729A83747D3BE86E57AEE212`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 05:55 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `hilbert_tenth_problem_function_fields_char_p_v4.pdf` | 601,121 | `61093c193f68dcd24394ab7308852140e2a5ecc04b51fc3a21214d801bb427ac` |
| `hilbert_tenth_problem_function_fields_char_p_v4.tex` | 81,773 | `126e3401b6561f63f216201497812018f4953176eeb4fd7e701fc942a29299df` |
| `hilbert_tenth_problem_function_fields_char_p_v4_source.zip` | 29,664 | `20b6831c6e1537246d17da03fa6d4b5904683086ac9b0fe6994cab4da2bbb40b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `50f07ac740fcc9ab5a2c2ee6016e7202b0c6bbee43a8a4ceb503530095f9042b`) at **`2026-12-26 05:55:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `hilbert_tenth_problem_function_fields_char_p_v4.pdf.tsr` certifies `hilbert_tenth_problem_function_fields_char_p_v4.pdf` (SHA-256 `61093c193f68dcd24394ab7308852140e2a5ecc04b51fc3a21214d801bb427ac`) at **`2026-12-26 05:55:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `50f07ac740fcc9ab5a2c2ee6016e7202b0c6bbee43a8a4ceb503530095f9042b`) — **Pending Bitcoin confirmation — submitted 2026-12-26 05:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `hilbert_tenth_problem_function_fields_char_p_v4.pdf.ots` certifies `hilbert_tenth_problem_function_fields_char_p_v4.pdf` (SHA-256 `61093c193f68dcd24394ab7308852140e2a5ecc04b51fc3a21214d801bb427ac`) — **Pending Bitcoin confirmation — submitted 2026-12-26 05:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25647953
- **GitHub:** https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25647953`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_hilbert-tenth-problem-function-fields-char-p`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_hilbert-tenth-problem-function-fields-char-p (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `hilbert_tenth_problem_function_fields_char_p_v4.pdf` and `hilbert_tenth_problem_function_fields_char_p_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
