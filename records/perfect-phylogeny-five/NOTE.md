# Local compatibility for five-state characters

**The proposed result $f(5)=7$ awaits independent review.**

**LEAN-VERIFIED** for the specific formal statements identified below  
**EXACT COMPUTATION** for the finite searches and formula checks

Tanmay Patil · 28 December 2026 · AI-assisted discrete mathematics

[Paper (PDF)](Five-state-compatibility.pdf) · [Paper (Markdown)](Research-note.md) · [Source and replay package](OpenBio-five-state-2026-12-28.zip) · [Verification guide](VERIFICATION.md) · [File digests](SHA256SUMS)

## Question

A character partitions a finite nonempty set of leaves into states. A tree displays the character if the subtrees spanned by distinct states are vertex-disjoint. A family is compatible when one tree displays all of its characters. Every leaf belongs to a state in each character. A singleton counts as one state.

Suppose each character uses at most five states. How many characters must we examine together to detect incompatibility? [Shutters, Vakati and Fernández-Baca](https://arxiv.org/abs/1205.5779) established that checking six can miss an obstruction. The proposed upper bound is **seven**. The paper also proposes that a minimally incompatible family of seven characters must use all five states in every character.

## Why the number of states matters

Suppose a family is incompatible even though every seven or fewer characters have a common tree. Choose such a family with the fewest characters, then the fewest taxa, then the fewest states in total. Deleting any character restores compatibility.

Now merge a singleton state into another state of the same character. The modified family is still incompatible, since a display would let us split the singleton back off at its leaf. The state count has dropped, so minimality gives an incompatible subfamily of size at most seven. Choose a minimal one. It must contain the changed character, which now uses at most four states. The proposed seven-character arity result rules out size seven. Thus the witness contains **at most five unchanged characters**. Deleting any other unchanged character leaves that witness intact.

This is the counting restriction used in [Chapter 18](Research-note.md#18-families-of-eight-or-more-characters). To assess the premise, start with the [small tree search](Research-note.md#4-exhaustion-through-twelve-taxa), the [seven-character census](Research-note.md#16-the-census-for-seven-characters) and its [Boolean certificates](Research-note.md#17-boolean-certificates-for-seven-characters). The [last construction](Research-note.md#24-neighbouring-characters-and-the-upper-bound) shows how the argument finishes once the preceding reductions hold.

## What can be checked separately

* **[A finite test for any specified threshold](Finite-threshold-tests.pdf).** For any state limit and proposed threshold, a Lean-verified procedure decides the local compatibility implication. For five states at threshold seven, any failure has a witness with at most 13 characters and 27 taxa. The bounds are theoretical. Running the full enumeration would be costly.
* **A formal reduction.** The Lean theorem `Five.Window.finite_test` reduces the two assertions together to an arity test on at most **16 taxa** and a compatibility test on at most **22 taxa and 11 characters**. This equivalence has no hypothesis about the output of a program. The proof of the two tests uses further arguments in the paper and external computations.
* **[Sharp local tests for partial splits](Sharp-local-tests.pdf).** Suppose each character has at most two nonsingleton states and at most $s$ states in all. For $s\ge4$ the exact threshold is $s$ on every fixed set of more than $(s-1)(s-2)$ taxa. Examples include six from 21 taxa and seven from 31. The proof is formalized in Lean. The main paper also treats smaller ground sets.
* **[Four rigid cores on eight taxa](Four-rigid-cores.pdf).** For six-character obstructions, the proposed minimum total number of states is 24. The two finite searches at equality find four cores. Lean verifies the displayed matrices, their rigidity and the classification of their extensions by repeated rows. The unrestricted lower bound and the exhaustion of possible cores use the finite computations.
* **[Computational appendix](Research-note.md#25-computational-checks-and-scope).** The appendix separates the structural lemmas, the finite searches and the propositional checks. The [verification guide](VERIFICATION.md) lists the main entry points and the intended scope of each result.

## Review and credit

The paper is a proof proposal for the five-state extension of [Left to Solve's local-obstructions problem](https://lefttosolve.com/biology/p/perfect-phylogeny-local-obstructions-four-states). No change to the four-state witness record is claimed. [Chapter 26](Research-note.md#26-sources-and-acknowledgements) credits prior constructions, reductions, finite calculations and discussion. The paper makes no claim of priority based on the absence of another submission.

Tanmay Patil directed the project. OpenAI Codex developed the arguments, wrote the Lean and computational sources, ran the checks and drafted the text. Parallel Codex agents contributed proofs and cross-checks. The formal and computational checks are local replays. Independent mathematical review is still needed for the full argument.

Original notes and data use [CC BY 4.0](../../LICENSE-NOTES). Original code uses the [MIT license](../../LICENSE-CODE). Third-party work retains its own terms.
