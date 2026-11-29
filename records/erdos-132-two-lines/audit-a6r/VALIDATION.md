# A6-R Stage III — Mechanical and substantive validation

Campaign 132-TWO-LINES. Validates `audit/a6r/STAGE2_REVIEW.md` (Stage II independent
review) against the pinned manuscript and the Stage I fixture, per GPT's A6-R ruling
(Stage III). Validator: fleet Stage III worker, 2026-11-29.

**Artifact identity (re-verified by sha256 before any check; all match, manuscript
not modified):**
- `publication/two-lines-final.tex` — `2d8ab3da16085ade899fd36836d4fb2c2844398243f48852b8c28e8dc8153ea8`
- `publication/two-lines-final.pdf` — `8ec6e27ba98e5167797becc8af90fa32acc47663506956ddb2d0c14fa34f57b5`
- `audit/a6r/OBLIGATIONS.md` — `21dc5f6755ce4b5a2d87c8839c62a3228cd1d04dab93bbd0d14cb6afb31a6d9a`

---

## Check 1 — Source references: PASS

- All 14 obligation IDs cited in STAGE2_REVIEW.md (V01–V14) exist in OBLIGATIONS.md.
- Every source-line range in the review's section headers is numerically identical to
  the range stated in OBLIGATIONS.md:
  V01 40-43 · V02 46 · V03 45-55 · V04 59-67 · V05 68-76 · V06 77-86 · V07 90-101 ·
  V08 102-104 · V09 106-110 · V10 114, 116-122 · V11 123-128 · V12 130 ·
  V13 29, 31-37 · V14 134-135, 137-138. (14/14 match; the only textual differences
  are OBLIGATIONS' parenthetical annotations, e.g. "(statement and full proof)".)
- Anchor verification against the pinned .tex: the labelled object each obligation
  names sits inside its claimed range — e:global line 41 ∈ 40-43; Plünnecke
  invocation line 46; ENR invocation line 51 and e:convex line 52 ∈ 45-55; l:row
  line 59 ∈ 59-67; e:parallel line 69 ∈ 68-76; e:factor line 78 and e:wigert line 82
  ∈ 77-86; l:pins line 90 ∈ 90-101; intersecting paragraph opens line 102 ∈ 102-104;
  V09 paragraph opens line 106 ∈ 106-110; V10 opens line 114, variance display in
  116-122; e:construct line 123 ∈ 123-128; intersecting construction line 130;
  definitions line 29, theorem lines 31-37; finite instance lines 134-135
  (incl. "211-2\cdot4=203" on line 135), three lines lines 137-138
  (incl. "R=3m-\lceil m/4\rceil" on line 138).
- Independent replication of the Stage I extraction check: all 31 fenced excerpts in
  OBLIGATIONS.md were re-tested as exact substrings of the pinned .tex (no
  normalization): 31/31 verbatim. Confirms EXTRACTION_CHECK.md.

## Check 2 — Quotations (NORMALIZED PRESENTATION standard): PASS — 0 fabricated

Standard applied (GPT ruling, prospective): permitted transformations are formatting,
whitespace, equivalent LaTeX delimiters, and faithful mathematical rendering only;
every mathematical token must be preserved — a dropped or altered radical, exponent,
sign, inequality direction, quantifier, denominator, or subscript is a fabrication.
Scope: every string in STAGE2_REVIEW.md presented in quotation marks as manuscript
(or packet-source) text (Q1–Q6), plus every displayed formula the review explicitly
attributes to the manuscript (T1–T12), checked to the same standard.

| # | Location | Item | Class |
|---|----------|------|-------|
| Q1 | header | "Rare distances on two lines" (title) | EXACT |
| Q2 | V06 | "$+1$" (of $2E\le\tau(N)+1$) | EXACT |
| Q3 | V14 | "Each is heavy" | EXACT |
| Q4 | V14 | "211 − 2·4 = 203" | NORMALIZED-OK |
| Q5 | summary | "$2u\in\mathbf Z$, since otherwise its distances to all $m$ row points are distinct" | NORMALIZED-OK |
| Q6 | D2 / V03 | ENR (2.3): $|S+T|\ge c\min(n\|T\|,\,n^{3/2}\|T\|^{1/2})$, "an absolute constant $0<c<1$" | NORMALIZED-OK |
| T1 | V01 | $D(P)-R(P)\le\binom n2/(n+1)<n/2$ (e:global) | EXACT |
| T2 | V02 | $\|i(-A)-j(-A)\|\le K^{i+j}m$ | EXACT |
| T3 | V03 | $\min(em^2,e^{3/2}m)$; "applied with the translating set $T=A\times A$" | EXACT |
| T4 | V05 | "at most $2w$ of the $q+1-j$ candidate pairs meet a hole" | EXACT |
| T5 | V06 | (e:wigert) as restated by the reviewer | NORMALIZED-OK (elision disclosed below) |
| T6 | V07 | $D\ge(1+b/2)m-O_b(m^{2/3})$ (l:pins statement) | EXACT |
| T7 | V09 | $R\ge D-O(1)\ge\|H\|+\|C\|-E-O(1)\ge 3n/2-E-O(1)$ | EXACT |
| T8 | V10 | variance formula $\operatorname{Var}(\log U)=\frac14\sum_{p\mid M}(\log p)^2\le\frac14\log p_r\log M$ | NORMALIZED-OK |
| T9 | V11 | $(n-2d)+(n-2s)>n$; $(1-o(1))2^{r-1}$ pairs | EXACT |
| T10 | V12 | $(m-1)+(1+\lceil(m-1)/2\rceil)=3n/2+O(1)$; $cn-r(n)\ge(1-o(1))2^{r-1}-O(1)$ | EXACT |
| T11 | V13 | Theorem 1 limit and positivity sentence | NORMALIZED-OK |
| T12 | V14 | factor pairs $(1,105),(3,35),(5,21),(7,15)$; lengths $53,19,13,11$; $R=3m-\lceil m/4\rceil$ | EXACT |

Counts: 18 items checked — EXACT 12, NORMALIZED-OK 6, **FABRICATED 0**.

Source text for every non-EXACT item:
- **Q4.** Review: "211 − 2·4 = 203". Source (.tex line 135): "giving
  $211-2\cdot4=203$ rare distances". Differences: whitespace around operators,
  `\cdot` rendered "·", hyphen-minus rendered "−". All tokens (211, 2, 4, 203,
  multiplication, subtraction, equality) preserved.
- **Q5.** Review: "$2u\in\mathbf Z$, since otherwise its distances to all $m$ row
  points are distinct". Source (.tex line 106): "The pin's horizontal coordinate $u$
  has $2u\in\ZZ$, since otherwise its distances to all $m$ row points are distinct."
  The quoted fragment is word-for-word identical except `\ZZ` — the manuscript's own
  macro for `\mathbb{Z}` — rendered `\mathbf Z`: the same symbol ℤ in a different
  font macro. No token dropped or altered. (The fragment is a partial quotation; the
  omitted lead-in is the review's own sentence frame, not manuscript text presented
  as quoted.)
- **Q6.** Review (D2): "$|S+T|\ge c\min(n|T|,\,n^{3/2}|T|^{1/2})$ with an absolute
  constant $0<c<1$". Packet source (`audit/claude-a6/SOURCES_ENR.md`, ENR Thm 1,
  eq. (2.3), p. 195): "|S + T| \geqslant c \min(n|T|, n^{3/2}|T|^{1/2}) …
  *with a certain absolute constant 0 < c < 1*." Differences: `\geqslant` rendered
  `\ge` (same relation), prose article "a certain" → "an". All mathematical tokens
  preserved.
- **T5.** Review (V06): "$\max_{N\le C_0n^2}\tau(N)=\exp\bigl((2\log2+o(1))
  \frac{\log n}{\log\log n}\bigr)$, which is (e:wigert)". Source (.tex lines 82-85):
  "$\max_{1\le N\le C_0 n^2}\tau(N) =\exp\left((2\log 2+o(1))\frac{\log n}
  {\log\log n}\right)$". **Disclosed elision:** the lower limit "1\le" of the max
  range does not appear in the reviewer's restatement. This is not a quotation (no
  quotation marks; it is the formula as the reviewer applies it, and his dependency
  statement D3 uses the same convention). It changes no value: in the manuscript's
  own passage (line 81) $N$ is a positive integer and $\tau$ "counts positive
  divisors", so the index set $\{N\le C_0n^2\}$ over the domain of $\tau$ is exactly
  $\{1\le N\le C_0n^2\}$. Every other token — variable, upper bound $C_0n^2$,
  $\tau(N)$, $\exp$, $2\log 2$, $o(1)$, $\log n/\log\log n$ — is exact. Classified
  NORMALIZED-OK with the elision disclosed here for Stage IV's judgment; it is not
  a dropped radical, exponent, sign, direction, quantifier, denominator, or
  subscript value, and the maximand and range are mathematically identical.
- **T8.** Source (.tex lines 118-120) uses `\tfrac`; the review renders `\frac`.
  Same fractions, display-size variant only. (The companion phrase "at least
  $\tfrac12(\log L)^{2/3}$", line 122, is reproduced exactly.)
- **T11.** Source (.tex lines 31-37) states the limit as an equation,
  $\lim_{n\to\infty}\frac{\log(cn-r(n))\,\log\log n}{\log n}=2\log 2$; the review
  renders the same assertion as a convergence arrow in its own derivation. The
  positivity sentence "Both deficits are positive for all sufficiently large $n$"
  is exact.

No quotation drops or alters a radical, exponent, sign, inequality direction,
quantifier, denominator, or subscript. In particular the intersecting construction's
"height $\sqrt M$" (line 130) is nowhere misquoted in the review; the review's V12
treats the pin height as $\sqrt M$ throughout.

## Check 3 — Numerics: PASS

**(a) Re-runs.** `python3 audit/a6r/recompute_instance.py` (Stage I) and
`python3 audit/a6r/stage2_recompute.py` (Stage II reviewer) were both re-run by the
validator; exit 0, deterministic outputs.

- recompute_instance.py output matches NUMERICS.md verbatim in every figure:
  22,366 pairs; 207 distinct; 203 rare; 4 heavy; mapping 11→394, 13→382, 19→354,
  53→214; shared (d,s) splits 394=190+204, 382=186+196, 354=174+180, 214=106+108;
  list sizes 105/106; max non-heavy multiplicity 210.
- stage2_recompute.py output matches every figure quoted in STAGE2_REVIEW.md:
  §A 22366 / D=207 / shared squares {121,169,361,2809} / heavy {121:394, 169:382,
  361:354, 2809:214} / R=203 / |H|=105 / |C|=106; §B three-line formula true for all
  m=2..40; §C n=80 mult 130/150, R=75; n=81 mult 132/152, R=77; §D |H|=78, |C|=40,
  total 118, |H∩C|=2, shared {16,64}, D=116; §E 1136 sets / 0 violations; §F moment
  diffs 0, 8.88e-16, 1.78e-15, 0.

**(b) Cross-check of the two independent computations** (different code, same exact
integer arithmetic on squared distances):

| Quantity | Stage I recompute_instance.py | Stage II stage2_recompute.py | Agree |
|---|---|---|---|
| total pairs | 22,366 | 22,366 | ✓ |
| distinct distances | 207 | 207 | ✓ |
| rare distances | 203 | 203 | ✓ |
| heavy count | 4 | 4 | ✓ |
| 11 → mult | 394 | 394 | ✓ |
| 13 → mult | 382 | 382 | ✓ |
| 19 → mult | 354 | 354 | ✓ |
| 53 → mult | 214 | 214 | ✓ |
| shared squared lengths | {121,169,361,2809} | {121,169,361,2809} | ✓ |
| list sizes \|H\|, \|C\| | 105, 106 | 105, 106 | ✓ |
| three-line R = 3m − ⌈m/4⌉, m=2..40 | (manuscript claim; Stage I prose) | verified all 39 cases | ✓ (see (c)/(d)) |

The heavy mapping is associated in the correct (non-reversed) order in both
computations and in the review: 11→394, 13→382, 19→354, 53→214.

**(c) Validator's own spot-checks** — `audit/a6r/stage3_spotcheck.py` (written
independently for this validation; different enumeration structure). Full output:

```
S1. V11 parallel construction, M = 15
  n=80: mult(d=8)=130 (claim 130), mult(d=4)=150 (claim 150)
  n=81: mult(d=8)=132 (claim 132), mult(d=4)=152 (claim 152)
S2. V12 intersecting construction, M = 15, n = 80
  |H|=78 (claim 78), |C|=40 (claim 40), |H cap C|=2 (claim 2), shared squared=[16, 64]
S3. V04 brute force, subsets of [0,L] containing 0 and L, L <= 16
  sets satisfying strict hypothesis: 1136 (claim 1136); violations: 0 (claim 0)
done
```

All of the reviewer's V11/V12 small-case claims reproduce exactly: parallel M=15,
n=80 multiplicities 130 (d=8) / 150 (d=4); n=81: 132 / 152; intersecting n=80:
|H|=78, |C|=40, |H∩C|=2 with shared squared lengths exactly {16, 64}.

**(d) Other numerical assertions in the review — internal consistency:**
- V04 brute force: **independently recomputed** (spot-check S3, own enumeration via
  combinations over interior subsets): 1,136 sets satisfy the strict hypothesis
  q0 < 3(s−1)/2 at L ≤ 16, conclusion holds for all, 0 violations. Matches the
  reviewer's claim exactly — not merely reviewer-attested.
- V10 moment check: reviewer's script §F gives mean/variance formula diffs of
  0, 8.88e-16, 1.78e-15, 0 for p_r ∈ {13,19,29} — consistent with the review's
  "agree … to <2×10^-15".
- V10 Chebyshev asymptotics: Var ≤ ¼·log p_r·log M ~ ½(log n)(log log n);
  t² = ¼(log L)^{4/3}; ratio 2 log log n / (log n)^{1/3} → 0. Algebra verified —
  internally consistent.
- V11 list sums: script §C gives |H|+|C| = 79 = n−1 (n=80) and 81 = n (n=81),
  matching the review's parity claims; R=75 ≤ 80−2·2=76 and R=77 = 81−2·2 as stated.
- V12 totals: separate total 118 = 3n/2 − 2 at n=80 (script §D), matching the
  review's even-n formula; the odd-n value 3n/2 − 3/2 follows from the same display
  (m=n−1) — algebra verified.
- V08 algebra: 2Bm − B(2B+1) = 2B(m−B) − B ✓; B = 2k + C(k,2) ≤ 104 at k ≤ 13 ✓;
  heavy count < 2B as stated.
- V14 closed-form multiplicity mult(d) = 2(106−d) + 2(106−s) reproduces
  394/382/354/214 and agrees with NUMERICS.md's within+cross splits
  (190+204, 186+196, 174+180, 106+108) ✓.
- V01 algebra binom(n,2)/(n+1) = n(n−1)/(2(n+1)) < n/2 ✓.

No numerics mismatch anywhere.

## Check 4 — Completeness: PASS

- All 14 obligations V01–V14 are present, each with a derivation, a verdict line,
  and a defect/effect line: 14 × "**Verdict: VERIFIED.**", 14 × "Defect location:
  none. Effect on Theorem 1: n/a (verified)."
- No GAP, ERROR, or UNRESOLVED verdict occurs (the only occurrence of those words
  is the summary's "No GAP, ERROR, or UNRESOLVED findings."). Hence no obligation
  required a defect location or Theorem-1 effect statement beyond the recorded
  "none / n/a".
- The reviewer asserts **no overall manuscript verdict**, as the protocol requires:
  header — "No overall verdict is given; Stage IV adjudication is separate.";
  closing — "Per instructions, no overall verdict on the manuscript is given here."
- The reviewer's stated artifact hash for the manuscript matches the pinned value,
  and the manuscript was not modified (hashes re-verified above).

---

**STAGE III VALIDATION: PASS**
