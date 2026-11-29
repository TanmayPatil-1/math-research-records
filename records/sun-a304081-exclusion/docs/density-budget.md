# The Erdős covering obstruction for A304081 — density budget

**Status: documentation of a parked research thread.** This note records
the density-budget computation for the Erdős-style covering approach to
Zhi-Wei Sun's A304081 conjecture, carried out on 2026-11-28 during a
proof-side reconnaissance of the conjecture. The covering line is
**parked, not active**: the computation below shows the approach is not
excluded by counting, but the decisive step (an exact-cover / ILP / SAT
attack at periods 5040–27720, or a hand-designed covering) was assessed
at days of solver time with success not guaranteed, and was not
authorized. Nothing in this note is a proof, a disproof, or progress
toward either prize attached to the conjecture. It is published so the
next investigator does not have to redo the counting.

Source material: `proof-recon/RECON.md` §3A and §1.7 of the research
workspace (computation: `covering.py`, full output `covering_out.txt`).
The small-period part of the table is independently verified in Lean in
`lean/Density.lean` (see "Verification status" below).

## The mechanism being tested

Erdős (1950) disproved the analogue "every odd n is a prime plus a
power of 2" by a covering system: a finite set of congruences such that
every exponent is killed modulo some prime. The same mechanism would
disprove A304081: find primes p₁,…,p_s and residues r_i such that,
simultaneously via CRT, every exponent pair (k, m) has
2^k + c·5^m ≡ n (mod p_i) for some i — i.e. p_i | n − t for every
admissible t — so every sufficiently large n in the CRT class has
a(n) = 0, with finitely many boundary cases settled by direct
computation.

Modulo p, the pair (k, m) matters only through
(k mod ord_p(2), m mod ord_p(5)). Prime p used with residue r covers
the fiber F_{p,r} = {(a, b) : 2^a + c·5^b ≡ r (mod p)} of the torus
(Z/ord_p(2)) × (Z/ord_p(5)), of density
d_p(r) = |F_{p,r}| / (ord_p(2)·ord_p(5)); one may choose the best r.
A covering with joint period L can use only primes with
ord_p(2) | L and ord_p(5) | L — exactly the prime divisors of
G(L) = gcd(2^L − 1, 5^L − 1) — and a necessary condition is the
**density budget** Σ_p d_p ≥ 1 over those primes (union bound), where
d_p = max_r d_p(r) satisfies 1/p ≤ d_p ≤ 1/max(ord_p(2), ord_p(5)).

## Results

- **c = 1 and c = 2 give identical densities for every prime** (the
  c = 2 value multiset mod p is 2× the c = 1 multiset under
  (k, m) ↦ (k+1, m), and ×2 permutes residues mod p). The two parities
  of the conjecture stand or fall together — the obstruction-level
  shadow of the A304081/A304122 equivalence formalized in
  `lean/Equivalence.lean`.
- **The density budget first exceeds 1 at L = 60** (exactly 21/20 =
  1.050) and grows slowly: L = 720 → 1.224; L = 2520 → 1.289;
  L = 5040 → 1.366; L = 27720 → 1.399; L = 110880 → 1.500. The union
  bound therefore **does not kill the covering at any period** — in
  sharp contrast to a generic sparse set, the fibers here are
  concentrated (d_p typically equals or nearly equals its maximum
  possible value 1/max(ord_p(2), ord_p(5))). The biggest contributor
  is p = 3 (d = 1/2), then p = 7 (1/6), p = 31 (2/15), p = 11 (1/10),
  p = 13 (1/12), p = 41 (1/20), p = 61 (1/60).
- **Density ≥ 1 is necessary, not sufficient**: exact covering is a
  combinatorial tiling question. Greedy set-cover on the joint torus
  (one residue per prime, all usable primes) covers 82.33% of
  (Z/720)² at period 720 and 85.15% at period 5040, with the gain
  sequence decaying smoothly — greedy saturates far short of a tiling
  despite the 36.6% density slack at period 5040. Greedy failure does
  not prove no exact covering exists; no covering is within easy
  computational reach either.

Per-prime data at the crossing (all exact):

| p | ord_p(2) | ord_p(5) | d_p |
|---|----------|----------|-----|
| 3 | 2 | 2 | 1/2 |
| 7 | 3 | 6 | 1/6 |
| 11 | 10 | 5 | 1/10 |
| 13 | 12 | 4 | 1/12 |
| 31 | 5 | 3 | 2/15 |
| 41 | 20 | 20 | 1/20 |
| 61 | 60 | 30 | 1/60 |

Budgets below the crossing: L = 2, 4, 8 → 1/2; L = 6 → 2/3;
L = 12, 24 → 3/4; L = 36 → 5/6; L = 48 → 13/16.

## Verification status

Verified in Lean (`lean/Density.lean`, axiom-audited): the orders,
maximal fiber counts, and exact densities for every prime in the table
above and for the sub-crossing periods (p ∈ {3, 7, 13, 17, 19, 37});
the budget sums as exact rationals, including the crossing
budget(60) = 21/20 > 1 with all smaller table budgets < 1; the values
G(L) and their prime factorizations for L ∈ {2, 6, 12, 36, 48, 60};
the completeness of the prime list at L = 60 (the seven primes are
*all* prime divisors of G(60), so 21/20 is the full budget, not a
partial sum); and the c = 1 / c = 2 density identity at each of these
primes.

Not re-verified in Lean: the large-period budgets (L = 720 … 110880,
up to 1.500). Those tori are too large for kernel evaluation; the
numbers remain exact Python computations from `covering.py` (with the
large-torus primes entering via the rigorous upper bound
1/max(ord_p(2), ord_p(5)), as recorded in `covering_out.txt`), and are
reported here as such.

## What would un-park this thread

A positive construction signal: an exact-cover / ILP / SAT verdict at
some period 5040–27720 (UNSAT kills that period rigorously; a covering
at any period is a disproof of the conjecture after CRT + finite
verification), or a hand-designed covering in Erdős's style exploiting
the concentrated fibers (p = 3 covering 1/2, and the near-maximal d_p
values, are unusually favorable raw material).
