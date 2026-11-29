# Audit prompt — paste into a fresh conversation, with the attachments listed below

**Attachments:** (1) the manuscript PDF, "Rare distances on two lines"
(`two-lines-final.pdf`); (2) `SOURCES_ENR.md` — verbatim quotations from
Elekes–Nathanson–Ruzsa, "Convexity and sumsets," *J. Number Theory* 83 (2000),
with pinpoints; (3) `COMPUTE_FACTS.md` — raw enumeration counts for the
manuscript's finite instance.

---

You are acting as an independent referee for a short research manuscript,
"Rare distances on two lines." You are seeing this manuscript for the first
time. Your task is a full mathematical audit: not a summary, and not a
plausibility check. Reconstruct the arguments yourself, from the manuscript
and the attached sources, and report exactly where the argument holds, where
it is incomplete, and where you could not reconstruct a step.

## What to audit

The manuscript's Theorem 1, both supporting lemmas, the constructions, and the
finite instance. In particular, independently reconstruct each of the
following critical deductions — do not take the manuscript's word for any of
them; derive each one yourself and check the manuscript's derivation against
yours:

1. **The convexity estimate.** The manuscript invokes Theorem 1 of
   Elekes–Nathanson–Ruzsa to bound a set $S$ of $e$ points on the graph of a
   strictly convex function, under a containment $S + (A \times A) \subset
   W_1 \times W_2$ with $|W_1|, |W_2| = O_K(m)$, concluding $e = O_K(m^{2/3})$
   (equation (e:convex)). Using the verbatim statement of ENR Theorem 1,
   equation (2.3), in the attached `SOURCES_ENR.md`: check whether the
   substitution $T = A \times A$ is a legitimate instantiation of (2.3);
   identify ENR's variables with the manuscript's; and derive
   $e = O_K(m^{2/3})$ from (2.3) and the containment, in both branches of the
   minimum. Check the role of the constant in (2.3): what does the manuscript
   need it to be independent of, and is that what (2.3) provides? Check the
   hypotheses on the function and on $S$ at each use site (the parallel case
   and inside the pins lemma).
2. **Lemma l:row (the row-rigidity lemma).** Reconstruct the subgroup
   argument in full: the projection to $\mathbf{R}/L\mathbf{Z}$, the
   difference set $S - S$, the majority-intersection step
   $|S \cap (S + x)| > |S|/2$, the conclusion that $S - S$ is a subgroup, and
   the identification of the progression. Check the hypothesis threshold
   $q_0 < 3(s-1)/2$: where exactly is the factor $3/2$ used, and does the
   argument go through at the stated threshold? Check the claimed bound on
   the number of terms ($q_0 + 1$) and the endpoint claim.
3. **The pins lemma and the intersecting case.** Reconstruct the pins lemma
   (Lemma l:pins): the per-pin length lists, the overlap bounds via the
   convexity estimate (including the two-pin, unequal-height comparison and
   its sign splits), and the assembly $D \ge (1 + b/2)m - O_b(m^{2/3})$.
   Then reconstruct the intersecting-case finish: why at most 13 points lie
   off the larger line; why there are few heavy lengths (the within-row
   counting bound $tm - t(t+1)/2$ and its application); why all off-line
   points share a single absolute height and number at most two; and the
   final assembly $R \ge 3n/2 - E - O(1)$.
4. **The factor-pair bound and the divisor step.** Reconstruct the
   integrality step: why an overlap forces $2s, 2d \in \mathbf{Z}$ and
   $(2d - 2s)(2d + 2s) = 4h^2 =: N$ with $N = O(n^2)$; why the factor pair
   determines $d$ and $s$ (including equal factors); the bound
   $2E \le \tau(N) + 1$; and how Wigert's maximal-order formula for
   $\tau$ yields the constant $2 \log 2$ in the limit of Theorem 1.
5. **The construction.** Reconstruct the lower-bound (sharpness) argument:
   the choice of the squarefree $M$ as a product of initial odd primes under
   the cutoff $L^2 \exp(-(\log L)^{2/3})$; the prime-number-theorem estimates
   $\log M \sim 2 \log n$ and $r \sim 2 \log n / \log \log n$; the
   Chebyshev argument over a uniform random divisor of $M$ producing
   $(1 - o(1)) 2^{r-1}$ factor pairs $a < b < L$ with $ab = M$; the shared
   lengths $d = (b+a)/2$, $s = (b-a)/2$; and the multiplicity computation
   $(n - 2d) + (n - 2s) > n$ in both parities of $n$ for the parallel
   construction, and the corresponding count for the intersecting
   construction.
6. **The finite instance.** Independently recompute the 212-point example
   (two rows of 106 unit-spaced points, squared height 105): the shared
   lengths, their multiplicities, the number of rare distances, and the
   number of distinct distances. Compare your numbers against the manuscript
   and against the attached `COMPUTE_FACTS.md`. Show your enumeration method
   (exact arithmetic on squared distances).

Also audit, at the same standard: the global bound (e:global); the parallel
case's deduction that the two rows' steps coincide; the $2t \in \mathbf{Z}$
step; and the manuscript's closing three-lines paragraph — check its
formula $R = 3m - \lceil m/4 \rceil$ for the stated configuration.

## Reporting requirements

- **Quotations.** Every claim you attribute to the manuscript must be
  supported by a verbatim quotation from it, given in quotation marks,
  together with a pinpoint (section heading or equation/lemma label, e.g.
  "Lemma l:row, proof, first paragraph" or "equation (e:factor)"). Do not
  paraphrase inside quotation marks. If you cannot quote it, do not attribute
  it.
- **External sources.** For every claim about an external source (ENR,
  Wigert, Petridis, or any other), mark it **VERIFIED** — with the pinpoint
  you checked it against (for ENR, the attached extract) — or **UNVERIFIED**.
  Do not present an unverified external claim as established.
- **Reconstruction failures.** Wherever you could not reconstruct a step,
  say so explicitly, naming the step and what is missing. "I could not
  reconstruct X" is a required output where it applies, not an admission to
  avoid.
- **Findings.** List every finding with a severity:
  **ERROR** (a false statement or invalid deduction),
  **GAP** (a deduction that does not follow as written but might be
  repairable),
  **REPAIR** (a definite fix needed: wrong constant, missing case, imprecise
  statement),
  **NOTE** (exposition or precision issue that does not affect validity).
  Each finding must cite the quotation and pinpoint it rests on.
- **Verdict.** End with exactly one overall verdict for Theorem 1 and its
  proof as written: **SOUND**, **SOUND WITH REPAIRS**, or **UNSOUND** —
  followed by the list of findings that determine it.

Do not soften findings to be agreeable, and do not manufacture findings to
appear thorough. Report what the reconstruction actually shows.
