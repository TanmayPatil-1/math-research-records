# A6 blind Claude audit — report as returned

Returned by the auditor (Claude, blind packet audit/claude-a6/) via the owner,
2026-11-29 ~16:21 ET. The owner ran the audit manually (his Mac was off) and
pasted the report verbatim. The auditor's preamble, received in the same
message: "From Claude I've finished the exact-arithmetic checks (finite
instance, constructions, three-line formula, Lemma 2 brute force) and am now
checking the external citations before writing the report."

---

# Audit of "Rare distances on two lines"

I cite by printed numbers. Equation (1) is e:global, (2) is e:convex, (4) is e:factor, Lemma 2 is l:row, and Lemma 3 is l:pins. I reconstructed every step independently. I also ran exact-integer scripts on squared distances (finite instance, both constructions, the three-line formula) and a brute-force test of Lemma 2.

**Verdict: SOUND WITH REPAIRS.** I found no invalid deduction. There is one definite fix, in the intersecting construction.

## 1. Convexity estimate (2)
- **Identification.** ENR's n is e = |S|, and ENR's S is the manuscript's S. T is the manuscript's translating set A×A, a finite subset of R² with |T| = m². The manuscript says "applied with the translating set T = A × A".
- **Derivation.** (2.3) gives |S+T| ≥ c·min(e·m², e^{3/2}·m). The containment gives |S+T| ≤ |W₁||W₂| ≤ C_K·m².
  - Branch 1: e ≤ C_K/c = O_K(1).
  - Branch 2: e ≤ (C_K/c)^{2/3}·m^{2/3}.
  - Since m ≥ 1, both give e = O_K(m^{2/3}).
- **Constant.** The manuscript needs c to be independent of S, T, the convex function (h varies with P) and K. K enters only through |W_i|.
- **ENR (VERIFIED against the extract only).** SOURCES_ENR.md, printed p. 195, states (2.3) "with a certain absolute constant 0 < c < 1". I did not check the publisher PDF.
- **Use sites.** The functions √(s²+h²) and √(s²+h²−j²) (for h²>j²) are strictly convex. Points on a graph have distinct abscissae, T is finite, and W_i are translates of X±X or X+X−X.
- **Petridis (VERIFIED, arXiv version).** Theorem 1.2 there says |A+B| ≤ α|A| implies |kB − lB| ≤ α^{k+l}|A| when k+l > 1. This covers the manuscript's i=0, j=2 case.

## 2. Lemma 2 (l:row)
I reconstructed it in full.
- **Projection and difference set.** Projecting to R/LZ gives |S̄| = s−1. The positive differences give d distinct residues forming T, and S̄ ⊂ T∩(−T). So S̄−S̄ = T∪(−T) and q ≤ 2d−(s−1) = q₀.
- **Where 3/2 is used.** Only here: "intersect in at least 2|S| − q > |S|/2 points". This needs q < 3(s−1)/2, which holds since q ≤ q₀.
- **Threshold.** The strict inequality is essential. At equality the two majority sets can be disjoint, so the proof does not go through there.
- **Subgroup and progression.** Two majority subsets of S meet, so x−y ∈ S−S. Hence S−S is a subgroup of order q, equal to the multiples of L/q. Since 0 ∈ S̄, the set lies in {0, L/q, …, L}, which has q+1 ≤ q₀+1 terms with the endpoints extreme.
- **Brute force.** I tested all integer sets in [0,L] containing 0 and L, for L ≤ 22. There were zero violations under the strict hypothesis. I also found none at equality, so tightness is not established.

## 3. Lemma 3 and the intersecting case
- **Lemma 3 reconstruction.**
  - Each pin sees at least ⌈m/2⌉ lengths on the row.
  - Row–pin overlaps are O_b(m^{2/3}), using two sign cases.
  - Pin–pin overlaps are O_b(m^{2/3}), using four sign cases and the convex function t = √(s²+h²−j²).
  - Bonferroni then gives D ≥ (m−1) + b·m/2 − O_b(m^{2/3}).
- **k ≤ 13.** If k ≥ 14 there are at least 7 absolute heights. Then D ≥ 9m/2 − o(n) ≥ 9n/4 − o(n) > 2n, contradicting (1).
- **Few heavy lengths.**
  - B = 2k + C(k,2) ≤ 104.
  - The within-row count is Σ_i min(t, m−i) = tm − t(t+1)/2.
  - 2B heavy lengths would need more than 2B(m−B) pairs, so the number of heavy lengths is less than 2B and D ≤ R + O(1).
- **At most two off-line points, one height.** Two heights give D ≥ 2m − O(n^{2/3}) with m ≥ n−13, which is more than 3n/2 + O(1). Signed height is injective along a line, so there are at most two points.
- **Final assembly.** |H| + |C| ≥ 3n/2 − 4, so R ≥ 3n/2 − E − O(1).

## 4. Factor pairs and Wigert
- **Integrality.** Overlap forces 2s, 2d ∈ Z, where 2t ∈ Z comes from injectivity of |·| on t+Z (or 2u ∈ Z in the intersecting case). Then (2d−2s)(2d+2s) = 4h² = N is a positive integer, and N ≤ 4d² = O(n²).
- **Divisor bound.** d = (x+y)/4 and s = (y−x)/4 are determined by the factor pair x ≤ y, and equal factors are allowed. So E ≤ ⌈τ(N)/2⌉ and 2E ≤ τ(N)+1.
- **Wigert.** With log N ≤ 2 log n + O(1), τ_max = exp((log 2)(2 log n)/loglog n·(1+o(1))), so the constant is 2 log 2. Elsholtz–Technau–Technau state max_{n≤x} log d(n) = (log x / log log x)(log 2 + o(1)). This is VERIFIED via that secondary statement. I did not access Wigert's 1907 paper.
- **Deficit bounds.** Parallel: n−R ≤ τ(N)+2. Intersecting: 3n/2−R ≤ τ(N)/2 + O(1).

## 5. Construction
- **PNT estimates.** log M ∼ 2 log n, p_r ∼ log M, and r ∼ 2 log n/loglog n all check out.
- **Chebyshev.** Var ≤ ¼·log p_r·log M, and the boundary distance is at least ½(log L)^{2/3}. The failure probability is O(loglog L/(log L)^{1/3}), so (1−o(1))·2^{r−1} pairs a<b<L.
- **Parallel multiplicity.** The multiplicity is (n−2d)+(n−2s), which I checked by brute force for n = 210, 211, 212, 213. It exceeds n exactly when d+s < n/2.
- **List sizes.** They sum to n−1 for even n and n for odd n. The manuscript's "at most n" is correct.
- **Intersecting count.** No length there is heavy, since multiplicity is at most (m−d)+2 ≤ n+1−d ≤ n. The gain comes entirely from distinct distances, and R ≤ D suffices. For n=212, M=105: D = R = 312 = 316 − 4.

## 6. Finite instance (exact arithmetic)
I counted dx² within a row and dx²+105 across rows, over all 22,366 pairs.

| Quantity | Mine | Manuscript | COMPUTE_FACTS |
|---|---|---|---|
| Shared lengths d (with s) | 11 (4), 13 (8), 19 (16), 53 (52) | 53, 19, 13, 11 | same |
| Multiplicities | 394, 382, 354, 214 | "Each is heavy" | same |
| Largest non-shared multiplicity | 210 | not stated | 210 |
| Rare distances | 203 | 203 | 203 |
| Distinct distances | 207 | not stated | 207 |

Everything matches. For even n, n−R = 1 + 2S_h + S_r, which is consistent with n−R ≤ 1+2E.

## Other items
- **Global bound (1):** correct, since heavy lengths number at most C(n,2)/(n+1).
- **Steps coincide:** correct. An irrational ratio gives disjoint segments. A rational ratio a/b with a≠b gives |H| ≥ 3n/4 − O(n^{2/3}).
- **2t ∈ Z:** correct.
- **Three lines:** the lists are disjoint, and the middle gap has (⌈m/4⌉−1) heavy offsets. So D = 3m−1 and R = 3m − ⌈m/4⌉. I confirmed this by brute force for m = 2..40.

## Reconstruction failures
No mathematical step failed. I had to supply two lines the manuscript omits: branch 1 of the minimum in (2), and the contradiction |C| ≥ m when 2u ∉ Z. I could not verify references [2], [3], [7], [8] and [9] (including arXiv:2606.26311) against any source. Those are UNVERIFIED.

## Findings
1. **REPAIR.** The intersecting construction says "one point at height M above ⌊(m−1)/2⌋". Shared lengths need d²−s² = M, so the squared height must be M (the parallel construction says "with squared height M"). Taken literally, the pairs in (6) are not shared: for n=212, M=105, (d,s)=(53,52) gives √(52²+105²) ≠ 53. Fix: write "at height √M".
2. **NOTE.** In (2) and Lemma 3, the letters A, n, m collide with ENR's A, n, and the parallel proof applies (2) to X=A∪B. Also, s, q and r are each reused for different quantities. State both branches of the minimum explicitly.
3. **NOTE.** "Lemma 3 would give D ≥ 2m − O(n^{2/3}) > 3n/2 + O(1)" needs m ≥ n−13, which comes from k ≤ 13, not from "m ≥ n/2".
4. **NOTE.** "The proof of Lemma 3 gives E = |H ∩ C| = O(n^{2/3})" is applied at b=1 with D ≤ 3n/2 + O(1), which is not literally D ≤ (1+b/2)m. Only |A−A| = O(m) is used, so it is fine.
5. **NOTE.** "(1−o(1))2^{r−1} − O(1)" is weaker by a factor of 2 than the parallel construction gives, which is harmless for the log limit.
6. **NOTE.** Reference [7] says "revision pinned at the link, accessed 29 November 2026" but gives no link or hash. Reference [6] cites Elsholtz–Technau–Technau with no title or venue.
7. **NOTE.** The disclosure says the note is "subject to completion of the author's substantive human review". This AI reconstruction does not satisfy that condition.

**Overall: SOUND WITH REPAIRS**, determined by finding 1. Findings 2–7 do not affect validity.
