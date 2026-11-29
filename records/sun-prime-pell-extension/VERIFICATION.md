# Verification — sun-prime-pell-extension

**Labels backed:** EXACT COMPUTATION (the full 100,000,000-value C
search) + INDEPENDENT CROSS-VALIDATION (the Python implementation's
re-checks of specified portions — see below). This record is **not**
labelled INDEPENDENTLY REPRODUCED: the second implementation did not
re-run the full range.

## Primality

Both implementations use trial division by the primes ≤ 37 followed
by Miller–Rabin with the base set {2, 325, 9375, 28178, 450775,
9780504, 1795265022} (Jaeschke / Sinclair), deterministic for all
n < 2⁶⁴ (the C code uses __int128 mulmod; the Python code uses
built-in modular exponentiation). At the magnitudes searched
(~5×10¹³) this is an exact primality determination, not a
probable-prime test. (As implemented in `search.c` and `check.py`;
verified by reading the code.)

## Validation below the known bound (must be empty, and was)

- Python (`check.py`): all n in [6, 200,000] — 0 failures; class
  n ≡ 120 (mod 210) up to 10⁷ (47,619 values) — 0 failures.
- C (`search.c`): the same 47,619 class values — 0 failures, agreeing
  with Python.

## The new range

- C ran the full 100,000,000-value extension:
  n = 50,000,000,000,070 … 50,020,999,999,860 (class n ≡ 120 mod 210).
- `logs/coverage.log` — 101 lines: one checkpoint per 10⁶ values, each
  recording checked count, last n, cumulative failures (0 throughout),
  elapsed time and rate; final line `DONE checked=100000000
  last_n=50020999999860 failures=0 elapsed_s=1365.1`.
- `logs/failures.txt` — empty.
- Python independently re-checked the head (first 20,001 values) and
  tail (last 200,001 values) of the new range: 0 failures, agreeing
  with C. That is 220,002 of the 100,000,000 values; the remaining
  99,779,998 values were checked by the C implementation only.

## Files in this folder

- `search.c`, `check.py` — the two implementations.
- `logs/coverage.log`, `logs/failures.txt` — the production run's
  checkpoint log and (empty) failure list.

(The compiled `search` binary from the original run is not included;
`search.c` is the source of record.)

## Provenance

Bucephalus agent, 2026-11-27, directed by Tanmay Patil. Source
document: `sun-pell/NOTES.md`.
