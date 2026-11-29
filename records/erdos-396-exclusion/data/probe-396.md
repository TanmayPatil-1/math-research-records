# Probe report: Erdős #396 (primary) + Erdős #643(ii) inventory

Agent probe under GPT's CONDITIONAL GREEN LIGHT for the Left to Solve 24h Erdős event.
Local research only — no PRs, no submissions, no external messages.
Time spent: ~35 minutes wall (inventory + tooling + validation + ~10 min of search across two windows).

---

## 1. Erdős #396 — full open-step inventory

Problem: for every k, does there exist n with `Nat.descFactorial n (k+1) ∣ Nat.centralBinom n`?

Reduction tree (exhaustive — the tree has exactly two reduction files):

| Step | Statement (essence) | Status |
|---|---|---|
| `erdos_396` (root) | ∀ k, ∃ n, descFactorial n (k+1) ∣ centralBinom n | OPEN (no proof file) |
| R1.H1 | k ≤ 4, least witnesses n = 1, 2, 2480, 8178, 45153 | **PROVED** (`proofs/Erdos396.erdos_396.R1.H1.lean`) |
| R1.H2 | k ≥ 5 | OPEN — reduced by R1.H2.R1 |
| R1.H2.R1.H1 | 5 ≤ k ≤ 16, all from Dehorty's single witness n = 20021368432952099 | **PROVED** (`proofs/Erdos396.erdos_396.R1.H2.R1.H1.lean`, Kummer-carry certificate, `decide +kernel`) |
| R1.H2.R1.H2 | ∃ n, descFactorial n **18** ∣ centralBinom n (the k = 17 witness) | **OPEN** ← probe target |
| R1.H2.R1.H3 | Propagation: existence at level k ≥ 17 ⇒ existence at level k+1 | **OPEN** — assessed, killed for this probe (see §3) |

Literature check (kill-criterion guard): OEIS A375077 lists smallest witnesses only through
k = 16 (a(16) = 20021368432952099, Dehorty, Jul 2026); no k = 17 witness is published there,
and the reduction file itself states "The remaining existence question begins at k = 17."
A k = 17 witness would be a new result, not a reproduction.

## 2. Chosen target: R1.H2.R1.H2 — certifiable witness search for k = 17

Why this step: it is the only open #396 step with genuine content that is attackable by a
bounded probe — an existential statement closable by a single certifiable witness, exactly
GPT's suggested angle (valuations / Kummer carries). The certificate format is already
established by the merged H1 proof (prime-factor list of the falling factorial + per-prime
carry counts, checked by `decide +kernel`), so a found witness converts mechanically to a
Lean proof in the same style.

### Tooling (C++, per compiled-language rule)

`~/workspace/lefttosolve/event-nov28/work-396/search.cpp` — exact checker + search:
- Condition per prime p: `v_p(∏_{i=0}^{17}(n−i)) ≤ carries_p(n)`, where
  `carries_p(n) = #{i ≥ 1 : p^i ≤ 2·(n mod p^i)}` = v_p(C(2n,n)) by Kummer's theorem
  (same definition as the merged certificate).
- Factorization: trial division (primes ≤ 10⁵ fast path / ≤ 10⁶ exact path) +
  deterministic Miller–Rabin for 64-bit + Pollard rho for residuals.
- Principled pruning in the fast path: a residual prime factor r of any interval number
  with r² > 2n and r > 34 has carries_r(n) = 0, so the candidate dies immediately;
  partial valuations are also checked against carry budgets as they accumulate
  (valuations only grow across the 18 factors).

Validation (all correct):
- n = 2480 (k=2), 8178 (k=3), 45153 (k=4): PASS.
- Dehorty's n = 20021368432952099 at k=16: PASS.
- Same n at k=17: FAIL, obstructed by exactly one prime — p = 39679 divides the new
  factor (n − 17) with v_p = 1 but carries_p(n) = 0.
- Fast checker vs exact checker: agreement on 300/300 random candidates near 10¹³.

### Search run and exact outcome

Two windows, ~4,300–7,000 candidates/s per window after the fast path:

| Window | Candidates tested | Witnesses found |
|---|---|---|
| n ∈ [20021368432952099, +8·10⁵) (Dehorty scale, incl. an earlier ~1.5·10⁵ slow-checker pass over the same start) | ≥ 950,000 | 0 |
| n ∈ [10¹⁵, 10¹⁵ + 10⁶) | ≥ 1,000,000 | 0 |

Total: **≥ 1.95 million candidates tested for k = 17, zero witnesses.**
No Lean proof was attempted: the step is existential and no witness exists yet to certify,
so there is nothing to compile (no Lean/lake invocation was made; the shared compile lock
was never needed). Search processes were stopped at the end of the probe.

Interpretation: consistent with the literature picture — a(16) ≈ 2.0×10¹⁶ was found by
Dehorty's exhaustive governor sieve, and a(17) is plausibly far larger. Random-window
sampling at these scales has a low per-candidate hit rate; a competitive k = 17 search
needs Dehorty's published sieve machinery (his GitHub search repo), i.e. a dedicated
compute lane, not an event-window sprint.

## 3. R1.H2.R1.H3 (propagation step) — killed for this probe

H3 asserts a general implication (existence at each k ≥ 17 ⇒ existence at k+1) whose proof
would essentially settle the open problem's inductive core. No principled approach exists
within probe scope (Pomerance-type density results are analytic and non-effective here).
Kill per GPT criteria: no tractable mechanism.

## 4. Erdős #643 part (ii) — inventory only (no proof attempts, per instructions)

Problem (ii): the forcing threshold for r-uniform families with no repeated disjoint union
is asymptotic to C(n, r−1) (extremal number ≤ C(n, r−1) + n eventually).

| Step | Statement (essence) | Status |
|---|---|---|
| R1.H1 | r = 3: extremalNumber n 3 ≤ C(n, 2) | **PROVED** directly (`proofs/…R1.H1.lean`) |
| R1.H1.R1.H1 | Pair-shadow Hall inequality for 3-uniform F-free families | OPEN |
| R1.H1.R1.H2 | Hall inequality ⇒ quadratic edge bound | **PROVED** |
| R1.H2 | r ≥ 4: eventually extremalNumber ≤ C(n, r−1) + n | OPEN — reduced by R1.H2.R1 |
| R1.H2.R1.H1 | Stability at star size (Huang–Ma–Yang Thm 1.3) | OPEN — reduced by R1.H2.R1.H1.R1 |
| R1.H2.R1.H1.R1.H1 | Local starification (delete ≤ ε-fraction of edges, align local centers) | OPEN |
| R1.H2.R1.H1.R1.H2 | Most vertex pairs share one center | **PROVED** |
| R1.H2.R1.H1.R1.H3 | Star deficit bound m ≤ n log n under alignment/density hypotheses | OPEN |
| R1.H2.R1.H2 | Quadratic deficit threshold (4rm < C(n−1−2r, 2)) | **PROVED** |

Kill-flag assessment (GPT's flag: finite enumeration with no path to a general statement):
- **The flag does not literally trigger on any open step** — every open step is a general
  asymptotic/combinatorial statement, not a finite enumeration.
- R1.H1.R1.H1 sits on a **redundant branch**: its parent R1.H1 is already proved directly,
  so closing it adds no progress toward the root.
- R1.H2.R1.H1.R1.H1 and R1.H2.R1.H1.R1.H3 are the two load-bearing open steps, but both are
  research-paper formalizations (Huang–Ma–Yang §§2–3: deletion method with real-valued
  tolerances; a logarithmic deficit estimate) — weeks-scale Lean work, far outside an
  event window.

## 5. Verdicts

- **Erdős #396 — CONTINUE (as a background compute lane only), no result this probe.**
  The k = 17 witness step (R1.H2.R1.H2) is real, open, unpublished, and mechanically
  certifiable if found; the validated C++ checker (`work-396/search.cpp`, fast path
  ~5–7k candidates/s/core) is ready to scale. But ≥1.95M sampled candidates at two scales
  found nothing, and the expected witness size argues for a Dehorty-style governor sieve
  rather than random windows. Do not spend event-window sprint effort here; H3 is KILLED.
- **Erdős #643(ii) — KILL for this event.** No open step is probe-tractable: one is on a
  redundant branch (parent already proved), the other two are paper-scale asymptotic
  formalizations. No finite-enumeration step exists to flag; nothing was attempted,
  per instructions.
