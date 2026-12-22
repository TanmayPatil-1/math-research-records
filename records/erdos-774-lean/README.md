# Erdős 774 in Lean · Reduction and counting proof

**LEAN-VERIFIED** for the reduction and the counting theorem · 20 December 2026

**Earlier proofs.** [Mark Lewko’s project](https://github.com/mrklwk/sidon-decomposition/blob/da9acc7e8752b9d75def28d6ed71bece592f771b/Solution.lean#L12-L18) already proves a uniform partition theorem for arbitrary abelian groups. [JenW1N’s solution](https://conjectures.io/problems/erdos774-erdos-774) covers the integer question. See the [comparison of the proofs](../erdos-774-prior-work.md). We make no priority claim.

The [proposed manuscript](../erdos-774-dissociated/README.md) asks whether a set of positive integers can be partitioned into finitely many dissociated sets if every finite sample contains a dissociated subset of at least a fixed positive proportion. Distinct finite subsets of a dissociated set have distinct sums.

This historical package proves the reduction and H2. The [later package](../erdos-774-uniform/README.md) proves both H1 and H2, composes them with the reduction and gives an explicit bound for abelian groups.

| Source | What Lean checks |
| --- | --- |
| [Target774.lean](Target774.lean) | `OMA.R_Erdos774_erdos_774_R2.main` reduces the full [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/774.lean) to H1 and H2. This is the file submitted in [Open Math Agents PR 328519](https://github.com/lefttosolve2/open-math-agents/pull/328519). |
| [Count774.lean](Count774.lean) | `OMA.solution` proves H2 for all admissible parameters. It imports the reduction for its definitions. |
| [verify.py](verify.py) | Builds both files, replays both modules and checks the following implication along with the axioms used by all 68 named theorems. |

```lean
import Count774

theorem DissPart.remaining :
    OMA.R_Erdos774_erdos_774_R2.H1 → type_of% @Erdos774.erdos_774 := by
  intro h
  exact OMA.R_Erdos774_erdos_774_R2.main h OMA.solution
```

## Where the counting argument helps

H2 controls the number of failing bit assignments when the available sets at every level have already been fixed. For each failing assignment, the proof chooses a witness and records counts by level, sign, vertex and bit string. It then takes a large dissociated subset of vertices appearing just once. For two assignments with the same record, agreeing outside this subset forces agreement inside it. Cancellation leaves two equal subset sums, so dissociation identifies the two subsets, one string at a time. A weighted count of possible records then bounds the fraction of failures by one quarter.

This estimate holds separately for each fixed input. H1 must make compatible choices even when changing one level changes the available sets at the others. H1 is a finite selection statement about arbitrary monotone families. Neither dissociation nor equality of subset sums occurs in its hypotheses. The proposed geometric argument for this step appears in [the paper](../erdos-774-dissociated/erdos-774.pdf).

## Reproduction

Python 3.10 or later suffices for the package script. To rebuild, use Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and the Formal Conjectures revision linked above. From this directory, with `elan` and `lake` available, run

```sh
python3 check_package.py
git clone https://github.com/google-deepmind/formal-conjectures.git fc
git -C fc checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd fc && lake exe cache get)
python3 verify.py --fc fc --logs recheck-logs --report recheck.json
```

The first command checks the file hashes, statements and saved reports. The final command builds the dependencies, compiles with implicit variables disabled and warnings treated as errors, then runs `leanchecker` and checks 69 axiom reports. The module docstring style check is disabled. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See [the recorded replay](verified.json) and [the local Open Math Agents checks](local-verdict.json). The project checks used the local reduction as a prerequisite. Their verdicts describe local checks only. Upstream review and merge decisions belong to the maintainers.

Tanmay Patil directed this AI-assisted research. OpenAI Codex developed the argument, wrote the Lean and Python sources and performed the checks. See [NOTICE](NOTICE), the [Apache 2.0 code license](LICENSE), the [CC BY 4.0 notes license](../../LICENSE-NOTES) and the [manuscript references](../erdos-774-dissociated/erdos-774.tex).
