# Status index

Every record in this repository, with its verification-status label
(legend in [README.md](README.md)). The label at the top of each
record's `NOTE.md` is authoritative; this table is the index.

## Records

| Record | Status label | One-line content |
|---|---|---|
| [Essential quartets and partial splits](records/quartet-systems/NOTE.md) | LEAN-VERIFIED (specified statements) and EXACT COMPUTATION (finite cases) | [Replay guide](records/quartet-systems/VERIFICATION.md) for the leading term, restricted bounds and finite certificates. Written extensions await review. |
| [Five-state perfect phylogeny](records/perfect-phylogeny-five/NOTE.md) | LEAN-VERIFIED (reduction) and EXACT COMPUTATION (finite cases) | The [proposed five-state upper bound](records/perfect-phylogeny-five/Research-note.md) awaits independent review. |
| [GTFS check coverage](records/gtfs-check-coverage/README.md) | EXACT COMPUTATION | [31 synthetic inputs and 87 archived schedules](records/gtfs-check-coverage/NOTE.md). The proposed build distinguishes partially run checks from blocked checks. |
| [GTFS test aggregation](records/gtfs-test-aggregation/README.md) | EXACT COMPUTATION | [62 omitted methods](records/gtfs-test-aggregation/NOTE.md) reproduced on two builds. A one-line change restores them. |
| [Railcheck](records/digitraffic-platforms/README.md) | EXACT COMPUTATION and INDEPENDENT CROSS-VALIDATION | [Six platform IDs](records/digitraffic-platforms/NOTE.md) absent from a paired schedule across 1,225 real-time updates. [Two source fixes](records/digitraffic-platforms/patch/README.md) checked against 95 selected tests and 3,645 synthetic cases. |
| [Eurostar platform assignments](records/eurostar-platforms/README.md) | EXACT COMPUTATION and INDEPENDENT CROSS-VALIDATION | [Seven published platform changes](records/eurostar-platforms/NOTE.md) across 63 qualifying visits. A second decoder and SQL join matched all 2,860 observations. |
| [Transit platform warnings](records/transit-platform-warnings/README.md) | EXACT COMPUTATION and INDEPENDENT CROSS-VALIDATION | [One real-time bulletin](records/transit-platform-warnings/NOTE.md) referenced four flagged platform IDs on scheduled trips. [Four earlier schedules](records/transit-platform-warnings/static/README.md) show a risk in two proposed warning exemptions. |
| [Short label checker](records/short-label-audit/README.md) | EXACT COMPUTATION and INDEPENDENT CROSS-VALIDATION | [32,728 one-extra-entry repairs](records/short-label-audit/VALIDATION.md) on two fixed examples. A 21-label solution can retain [at most six labels](records/short-label-audit/NOTE.md) from either example. |
| [Erdős #963, finite bounds](records/erdos-963-finite/README.md) | LEAN-VERIFIED and EXACT COMPUTATION | [Unique 86-point example](records/erdos-963-finite/Eight.lean), [nine-element guarantee at 165 in 1 through 170](records/erdos-963-finite/NineUpper.lean), and [equal-size sums](records/erdos-963-finite/Balanced.lean) in the shifted interval. The [41-point theorem](records/erdos-963-finite/Forty.md) uses a computer-assisted reduction and a Lean interval proof. The [argument through 511](records/erdos-963-finite/Ranges511.md) combines hand proofs and exhaustive computations. |
| [Erdős #963](records/erdos-963-seven/README.md) | LEAN-VERIFIED and EXACT COMPUTATION | [Unique maximum in the integer interval 1 through 47](records/erdos-963-seven/Sharp47.lean). The only 45-point obstruction omits 40 and 45. [Positive threshold](records/erdos-963-seven/Seven.lean) $m_7\ge46$ and [real examples](records/erdos-963-seven/Symmetric.lean) through size 91. A [separate computation](records/erdos-963-seven/Extensions.md) classifies sets containing a scaled copy of 1 through 20. The all-size inequality remains open. |
| [Erdős #774](records/erdos-774-complete/README.md) | LEAN-VERIFIED | Affirmative proof for sets of natural numbers. [Source](records/erdos-774-complete/Proof774.lean), [guide](records/erdos-774-complete/GUIDE.md) and [kernel replay](records/erdos-774-complete/verified.json). [Earlier results by Mark Lewko and JenW1N](records/erdos-774-prior-work.md). |
| [Erdős #774, abelian groups](records/erdos-774-uniform/README.md) | LEAN-VERIFIED | [Explicit color bound and indexed weights](records/erdos-774-uniform/Uniform774.lean). [Lewko’s earlier theorem](https://github.com/mrklwk/sidon-decomposition/blob/da9acc7e8752b9d75def28d6ed71bece592f771b/Solution.lean#L12-L18) already covers arbitrary abelian groups. [Composition](records/erdos-774-uniform/Joined774.lean) of the [merged reduction](https://github.com/lefttosolve2/open-math-agents/pull/328519) and [two submitted steps](https://github.com/lefttosolve2/open-math-agents/pull/335890) for the integer problem. [Kernel checks](records/erdos-774-uniform/checked.json). |
| [Erdős #774 reduction](records/erdos-774-lean/README.md) | LEAN-VERIFIED (reduction and H2) | Historical [reduction](records/erdos-774-lean/Target774.lean) and [counting theorem](records/erdos-774-lean/Count774.lean). The complete proof above supplies the remaining selection principle H1. |
| [Erdős #774 manuscript](records/erdos-774-dissociated/README.md) | PROOF (proposed, review pending) | The [manuscript](records/erdos-774-dissociated/erdos-774.pdf) uses a different geometric argument. The finite proof above verifies the abelian group conclusion and color bound. The manuscript’s geometric argument still requires review. [Source](records/erdos-774-dissociated/erdos-774.tex) and [finite checks](records/erdos-774-dissociated/VERIFICATION.md). |
| [Erdős #579](records/erdos-579-mask-optimum/README.md) | LEAN-VERIFIED | For $0<c\le1$, arbitrarily large $K_{2,2,2}$-free graphs have at least $(1/16+c/208)n^2$ unordered edges and independence number below $cn$. [Base proof](records/erdos-579-octahedron/NOTE.md), [finite theorem](records/erdos-579-mask-optimum/MaskOptimum.lean#L977) and [restricted optimum](records/erdos-579-mask-optimum/MaskOptimum.lean#L957). |
| [Erdős #642](records/erdos-642-fractional-chords/FIXED.md) | LEAN-VERIFIED | For $T>1$, $d\ge2$ and $T(1-1/T)^d<1$, a $d$-degenerate graph of arbitrarily large girth can have $\chi_f>T$ while every union of at most $p$ paths on $w\ge1$ vertices induces at most $(1+\varepsilon)(w-1)$ edges, for any fixed $p$ and $\varepsilon>0$. [Exact statement](records/erdos-642-fractional-chords/AuditFixed.lean). |
| [Erdős #640](records/erdos-640-fractional-paths/FOUR.md) | LEAN-VERIFIED | For every $N,p,g$, a graph with $\chi_f\ge N$ and odd girth above $g$ in which any union of at most $p$ simple paths induces a four-colorable graph. [Six-color base proof](records/erdos-640-fractional-paths/NOTE.md). [Merged shorter disproof](https://github.com/lefttosolve2/open-math-agents/pull/327485) for the ordinary chromatic number. |
| [Erdős #614](records/erdos-614-local-stars/THREE.md) | LEAN-VERIFIED | Exact minimum for $k+2\le n\le2k$, extended through $3k-1$ for $k\ge57$. [Sharp stability](records/erdos-614-local-stars/NOTE.md) for $k\ge32$ up to $2k$. |
| `records/sun-conj-3.16-strip` | PROOF + EXACT COMPUTATION | An elementary strip result for Sun Conj. 3.16 (proof, all m, §2) plus exact margins over 293,924,880 (m, n) pairs at m = 41..5000, zero failures (§3). |
| `records/sun-conj-3.24-bound-extension` | EXACT COMPUTATION + HEURISTIC-NEGATIVE SCREEN | Sun Conj. 3.24(ii) verified to 5×10⁵, extending Sun's stated 3×10⁵; part (i) re-validated to 5×10⁵; modular-obstruction screen negative for all M ≤ 64 (negative computational result, §4). |
| `records/sun-prime-pell-extension` | EXACT COMPUTATION + INDEPENDENT CROSS-VALIDATION | Sun prime+Pell class n ≡ 120 (mod 210): 100M values beyond 5×10¹³ checked by the C search (zero failures); head and tail portions (220,002 values) independently cross-validated in Python. |
| `records/sun-60-verifications` | EXACT COMPUTATION | Five domain-bounded verifications: Conj. 2.14(iii) exception set {25,35,44,46,105} within n ≤ 39,999; 2.10 equality exactly at n = 2, 26 within n ≤ 39,999; 2.3 tight cases (n = 1021: three witness pairs; n = 2617: one); 4.3(i)/4.10 margin tables. The 122 prime partition values used by Conj. 4.3(i) were certified prime by exact primality proofs (2026-11-28), upgrading that component from its initial probable-prime screen to full EXACT COMPUTATION. |
| `records/a306477-verification` | INDEPENDENTLY REPRODUCED | An additional independent computational reproduction of the A306477 counterexample discovered during the OEIS Open research effort (discovery credit: Adamczewski / Epoch AI; an earlier independent replication is Scott Sun's), with exhaustive search-domain documentation. |
| `records/erdos-396-exclusion` | EXACT COMPUTATION | Windowed exclusion for the k = 17 witness step of Erdős #396: no witness in two disjoint contiguous windows totalling 50,600,000 candidates (19,600,000 at the Dehorty scale ≈ 2.0×10¹⁶; 31,000,000 at the 10¹⁵ scale), 0 witnesses. |
| `records/shallit-19-pierce-scan` | EXACT COMPUTATION + INDEPENDENT CROSS-VALIDATION (partial scope) | Exact Pierce-expansion length table P(n) for n = 2..100,000 (99,999 rows; maximum 35, first attained at n = 93,596); 26 record-setting denominators; Shallit's lcm lower-bound construction verified for k = 3..42. Cross-validation covers the full segment n ≤ 2000, all 26 record-setting values, and 60 sampled values — scope stated in full in the note. |
| `records/althofer-diagnostics` | EXACT COMPUTATION + INDEPENDENT CROSS-VALIDATION + HEURISTIC-NEGATIVE SCREEN (diagnostic only) | Althöfer Prizes 1 & 2 bounded orbit diagnostics: cycle census over odd X = 5..99 with 250 starts each (outcomes classified as cycle only at X = 5; 11,914 of 12,000 trajectories hit caps and are undecided); Prize 2 single-orbit screen to 50,000 steps with no cycle (diagnostic only, proves nothing). Prize 0 is not addressed by this record. |
| `records/erdos-64-annealing` | SUPERSEDED — CALIBRATION DATA (EXACT COMPUTATION + INDEPENDENT CROSS-VALIDATION, scoped) | Erdős #64 (Erdős–Gyárfás) C₃₂ obstruction counts in simulated-annealing cubic graphs, kept as superseded calibration data: the search-side counts were overtaken by the 2026 verification frontier (Garcia; Ducoffe–Dumitru; Balaji), and the record's value is the documented calibration history, including its internal discrepancies. Claims nothing toward the $1,000 prize. |
| `records/erdos-132-two-lines` | PROOF (independently verified, A6-R protocol) — research manuscript, not journal-published | Sharp asymptotic for the two-line cases of Erdős #132 ("Rare distances on two lines"): lim log(cn − r(n))·log log n / log n = 2 log 2, c = 1 (parallel) / c = 3/2 (intersecting). Gate chain: GPT final review PASS → blind Claude audit INVALID (fabricated quotation) → A6-R structured verification PASS → GPT Stage IV ratification → author review + authorization (Nov 29, 2026). Previously submitted to Acta Mathematica Hungarica; no journal publication is claimed. Main theorem is not machine-verified; the record's Lean files cover the finite instance (complete, zero sorries, compile verdict pending) and an uncompiled three-line draft. |

## External registry entry

- [Erdős #781 on Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-12-000067&version=1): Lean-verified finite cubic upper bound registered on December 12, 2026 (leading upper coefficient 39/256). The same earlier bound also has an [archive proof and replay record](records/erdos-781-cubic-bound/README.md) on the default branch. It is separate from the stronger 512-row package below and from any upstream merge.

## December 12, 2026 release

See the [release index](records/december-12-2026-release.md). Each entry below includes the exact scope of the claim and a replay path.

| Record | Status |
|---|---|
| [Erdős #781 restart certificates](records/erdos-781-restart-certificates/NOTE.md) | LEAN-VERIFIED finite 256- and 512-row bounds |
| [Earlier Erdős #1052 branch exclusions](records/erdos-1052-branch-exclusions/README.md) | Earlier reproducible subcases; see the expanded package below |
| [Erdős #1052 restricted exponent interval](records/erdos-1052-exponents-3-to-23/NOTE.md) | PROOF + EXACT COMPUTATION for the stated branch only |
| [Erdős #470 three exact supports](records/erdos-470-three-exact-supports/NOTE.md) | EXACT COMPUTATION with offline certificates |
| [Two Lean helper files](records/lean-helpers-december-12/NOTE.md) | LEAN-VERIFIED, conditional or necessary results only |

## Archived computational coverage

- [OEIS A304081 coverage ledger](records/sun-a304081-exclusion/README.md) · [Zenodo archive](https://doi.org/10.5281/zenodo.24644838). The search tested 38,908,043,824 distinct integers on a checkpoint basis in selected arithmetic progressions, with no candidates reported. This is not contiguous coverage or a solution. Lean checks the ledger arithmetic and associated lemmas, not the entire search.

## Not housed here

Platform-tree Lean work (Erdős #132 / #19 steps) is published through
the fork `TanmayPatil-1/open-math-agents` as platform PRs, not in this
repository — see [README.md](README.md).

Unpublished and in-progress work is not listed in this index.
