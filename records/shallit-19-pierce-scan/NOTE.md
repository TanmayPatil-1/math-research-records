**Verification status: EXACT COMPUTATION + INDEPENDENT CROSS-VALIDATION (partial — see §3 for exactly what the second implementation checked)**

# Exact Pierce-expansion length table P(n) for n = 2..100,000, and verification of Shallit's lcm lower-bound construction for k = 3..42 (Shallit Problem #19 — data record)

**Summary.** Exact table of P(n) = max over 1 ≤ b ≤ n of P(n, b)
for n = 2..100,000 — the function tabulated as OEIS A268058 — with
the 26 record-setting denominators (the successive strict-record
positions of that sequence; cf. OEIS A006538). **Cross-validation
scope, stated plainly:** the independent Python implementation
(`verify.py`) re-checked the full range n = 2..2000, all 26
record-setting values, and 60 randomly sampled values (seed
20261127, fixed in the script) — 0 mismatches. **Above n = 2000,
the record-setting list and the maximum claim (P = 35) rest on the
C implementation (`pierce.c`) alone:** the cross-validation
re-checks the attained values at the record-setting and sampled
points; it does not re-derive maximality — it does not by itself
show that no other n ≤ 100,000 exceeds them.

## 1. The problem

Jeffrey Shallit, "Open Problems in Automata Theory: An
Idiosyncratic View", University of Waterloo, Open Problem 19 (£200)
— slides pp. 46–49 (`https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf`),
as quoted in the working record `shallit19/NOTES.md` §1:

> Let a > b > 0 be integers. Define b_0 = b and b_{i+1} = a mod b_i
> for i ≥ 0. Let P(a, b) be the least index n such that b_n = 0.
> Open Problem 19 (£200): Find good estimates for how big P(a, b)
> can be, as a function of a. It is known that P(a, b) = O(a^{1/3}).
> However, the true behavior is probably O((log a)^2). There is a
> lower bound of Ω(log a), which can be obtained by choosing
> a = lcm(1, 2, …, n) − 1, b = n. **I offer £200 for a significant
> improvement to either the known upper or lower bound.**

(The £200 offer is Shallit's own, in the slides quoted above; the
listing is mirrored at prizeproblems.org as "Shallit #19, £200".)

P(a, b) is the length of the Pierce expansion of b/a. The theory
frontier is not this record's subject: the best known upper bound
is now O(a^{β*+ε}) with β* = (41301 − 3√82849)/137480 ≈ 0.2941336553
(Davies, 27 Oct 2026, Lean-formalized; see `shallit19/NOTES.md` §2),
improving on Chase–Pandey (2022). The best general lower bound is
max_b P(a, b) ≫ log a / log log a (Chase–Pandey 2022), with the
Ω(log a) lcm construction above on a subsequence.

**Definition used in this record.** For an integer n ≥ 2, the scan
computes

> P(n) = max over 1 ≤ b ≤ n of P(n, b),

where P(n, b) is the number of steps of the iteration x → n mod x
starting from x = b until x = 0. (Notation warning: Shallit's
P(a, b) takes the modulus first; the scan's one-argument P(n) is
the maximum of P(n, ·) over all starting values, and the CSV's
third column is the argmax starting value b.)

## 2. This record

- **Exact table:** P(n) for every n = 2..100,000 — 99,999 values,
  each with an attaining starting value — in
  `shallit19/pierce_scan.csv` (columns n, P(n), argmax_b).
- **Maximum:** max P(n) over the range is **35, first attained at
  n = 93,596 with b = 59,745** (`pierce_scan.csv` row
  `93596,35,59745`). The value 35 is attained once more in the
  range, at n = 97,817 (b = 59,000), so 93,596 is the first, not
  the unique, attainer of the maximum. 93,596 is consistent with
  the existing OEIS A006538 entry (the record-setting-denominator
  sequence), independently recomputed here.
- **Record-setting denominators:** 26 values of n at which P(n)
  *strictly* exceeds all previous P values (`shallit19/records.csv`),
  from (n, P(n)) = (2, 1) to (93596, 35). A tie does not create a
  new record-setting denominator: P(97,817) = 35 ties the maximum
  but is not one. The record-setting denominator before the maximum
  is n = 23,399 with P = 34 (b = 14,735); note the sequence jumps
  (e.g. P goes 28 → 34 between n = 17,747 and n = 23,399), which is
  possible because P(n) is a per-n maximum, not a cumulative one.
  The table itself is OEIS A268058; the record-setting denominators
  are its successive record positions (cf. OEIS A006538).
- **lcm construction verified (Shallit's construction, quoted in
  §1 — no novelty claimed):** in the two-argument notation of §1,
  for a = lcm(1..k) − 1 and b = k the chain is k, k−1, …, 1, 0 —
  each j ≤ k divides lcm(1..k), so a ≡ −1 (mod j) at every step —
  i.e. **P(lcm(1..k) − 1, k) = k** exactly. This identity was
  confirmed computationally for **k = 3..42 only**
  (`shallit19/lcm_check.py`; a reaches ≈ 2.19×10¹⁷ at k = 42;
  k = 43 exceeds int64 and was not checked). No claim is made for
  k ≥ 43.
- **Growth observations (finite, descriptive only):** at the
  record-setting denominators, P(n)/log n rises from ~1.9 to ~3.4
  while P(n)/(log n)²
  falls from ~0.87 to ~0.27 — consistent with growth near c·log n
  over this range, and far below the Davies upper envelope
  (max over the range of P(n)/n^0.29413 ≈ 2.81).

**What is NOT claimed.** This is a **data record**, not a frontier
claim. It does not improve any upper or lower bound, does not
exhibit a parametric lower-bound family (the record-setting chains
beat the
lcm construction's ratio P/log a ≈ 1.0 by up to ~3.4× at isolated
finite n, which proves no asymptotic statement), and is not a
prize-eligible result for Shallit's £200, which requires a
significant improvement to a bound. No claim is made about P(n)
for any n > 100,000. For current theoretical bounds, see Jason
Davies, "Hankel determinants and the length of finite Pierce
expansions", Hexagon (hexagonmath.org), 27 Oct 2026 (Lean 4
formalization: github.com/jasondavies/pierce-length-bound);
nothing here reproduces or competes with that work.

## 3. Method and implementations, in exact detail

- **`pierce.c`** (C, gcc -O2) — the production computation. For each
  fixed n, chain lengths from every starting value are computed by
  an iterative memoized walk of x → n mod x: each x ∈ [0, n) is
  visited once, so the cost is O(n) modular operations per n.
  Output is appended to `pierce_scan.csv`, skipping n already done.
  Runtime ~63 s wall for n = 10,001..100,000 plus ~0.4 s for
  n ≤ 10,000 (on a loaded VM; `shallit19/NOTES.md` §4a).
- **`verify.py`** — an independent Python re-implementation by
  direct naive simulation of the remainder chain, with **no
  memoization and no code shared with `pierce.c`**. **Exactly what
  it checked, as recorded in `shallit19/NOTES.md` §4a:** the full
  range n = 2..2000 (1,999 values), all 26 record-setting values,
  and 60 randomly sampled values (seed 20261127, fixed in the
  script) — **0 mismatches** in each part. It did **not** re-check
  the full range n = 2..100,000: the table above n = 2000 rests on
  the C implementation alone, except for the record-setting and
  sampled values just stated (some of which overlap the 2..2000
  range). In particular, for n > 2000 the cross-validation confirms
  the attained values at the record-setting and sampled points;
  the maximality of those values over all starting values, and the
  completeness of the record-setting list, rest on `pierce.c`
  alone. This is why the label is cross-validation of specified
  portions, not full independent reproduction.
- **`lcm_check.py`** — independent Python script (big-integer
  arithmetic): builds lcm(1..k) incrementally, forms a = lcm − 1,
  and simulates the chain from b = k directly, checking
  P(a, k) = k for k = 3..42 (the script iterates from k = 2; k = 2
  is degenerate/skipped in effect, and it stops at k = 43, where a
  would exceed int64 — a limitation of the script's stated scope,
  not of Python's integers).
- **`analyze.py`** — derives `records.csv` and the growth ratios
  quoted in §2 from `pierce_scan.csv`.

## 4. Honest scope

The table is exact where it stands, but it is finite background
data: at n ≤ 10⁵ the actual maxima sit far under every proven
asymptotic envelope, so the table neither tests the upper-bound
theory at scale nor supports any asymptotic inference. Its durable
value is as a verified reference table (exact maxima and attaining
starting values to 10⁵, the 26-element record-setting-denominator
sequence, and an exact confirmation of the classical lcm
construction over k = 3..42) for any future lower-bound-family
investigation — e.g.
the scaling pattern noted in the working record, where the
n = 93,596 = 4 × 23,399 record-setting chain shares its entire
quotient tail with the n = 23,399 record-setting chain. That
pattern is an observation,
not a result, and is not pursued here.

## Source + Provenance

Working record: `shallit19/NOTES.md` in the program archive,
2026-11-27, with code and data in `shallit19/` (`pierce.c`,
`verify.py`, `lcm_check.py`, `analyze.py`, `pierce_scan.csv`,
`records.csv`). Provenance: Bucephalus agent(s), directed by
Tanmay Patil.
