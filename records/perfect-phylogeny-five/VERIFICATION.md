# Verification guide

Use the [paper](Research-note.md) alongside the [source package](OpenBio-five-state-2026-12-28.zip). The complete replay instructions and tool versions are in `REPLAY.md` in the archive. All paths after the first command block are relative to the extracted folder.

## First pass

From this record's directory on a machine with a POSIX shell, `unzip`, `shasum` and Python 3.11, run

```sh
shasum -a 256 -c SHA256SUMS
unzip OpenBio-five-state-2026-12-28.zip
cd OpenBio-five-state-2026-12-28
python3.11 -I -B check.py
```

This checks the recorded digests, inventories, totals, terminal tables and lower-bound example. The large enumerations and propositional refutations have separate replay commands. Some searches take hours.

## Formal theorems

Use Lean 4.36.0 and its bundled `leanchecker`. Run

```sh
(cd formal && sh check.sh)
```

The script builds 830 source modules in a fresh directory using the standard library, checks 2,759 named axiom reports and replays every module with the kernel checker. Each report uses a subset of propositional extensionality, classical choice and the quotient axiom. The outputs of the external searches do not enter this build as axioms.

For just the general partial-split theorem, use `(cd formal && python3.11 -I -B target.py ValueThreshold ValueException)`. The focused command checks 108 modules. To regenerate and compare the 173 generated Lean files, run `(cd formal && sh regenerate.sh)` with Python 3.10 or later. Neither step needs the finite census.

| File under `formal/` | Review target |
|---|---|
| `Partitions.lean`, `HullModel.lean` | Conversion between partitions, hierarchies and trees |
| `FiniteTest.lean`, `FiniteTest.md` | Exact logical reduction to the two tests, including the quantifiers |
| `Uniform.md`, `UniformBound.lean`, `MatrixTest.lean` | Decidability for each proposed threshold and state limit, independent of the five-state computations |
| `NarrowCriterion.lean`, `FiveWidths.lean` | Size bounds for each threshold and the standalone five-state test through 13 characters and 27 taxa |
| `FiveParts.md`, `FiveFinalShapes.lean` | Exclusion of five nonsingleton blocks in the seven-character minimum under the stated size and binary hypotheses |
| `ThreeOne.md`, `ScanConclusion.lean`, `ThreeOneCap.lean` | Under the seven-character arity assumption, exclusion of three blocks and one singleton in a larger minimum |
| `SixBound.lean`, `SixProof.md` | Kernel-checked bound on six taxa, independent of the number of states |
| `WeightWindow.lean` | Size and arity conditions for testing the six-character score |
| `ShapeTernary.lean`, `QuadConclusion.lean` | Shape restrictions in the seven-character minimum under the hypotheses in Chapter 25 |
| `SideBound.lean`, `WideTaxa.lean` | The limits of 16 and 22 taxa |
| `Strata.lean` | Separate size limits at 8, 9, 10 and 11 characters |
| `Sharp.lean`, `Ordinary.md`, `FourSpectrum.lean` | Common root, direct five-state argument and full four-state sequence for at most two blocks |
| `Potential.md`, `ValueThreshold.lean`, `ValueException.lean` | Sharp threshold for characters with at most two nonsingleton states and any state limit of at least four on sufficiently large ground sets. Smaller sufficient sizes when a taxon is a singleton at most once |
| `SevenTriad.md`, `TriadConclusion.lean` | Three blocks and one gap at seven characters under the size and arity hypotheses |
| `FourOne.md`, `FourConclusion.lean`, `FourReduction.lean` | Exclusion of four blocks and one gap assuming seven-character arity, and reduction to three blocks with two singletons given the small-instance bound |
| `FinalStep.md`, `Reciprocal.lean`, `RootExclusion.lean` | The neighbour graph and the last marked display under the respective geometric hypotheses of Chapter 24 |
| `Equality.lean`, `Equality.md` | Properties and extensions of the four explicit matrices |
| `ShapeReduction.lean`, `SevenLabels.md` | Implication from stated shape constraints, two six-character inputs and rejection of mathematical records |

The formal reduction verifies the equivalence of the proposed assertions with the tests. Establishing that both tests pass is a separate proof obligation.

For a parallel full replay use `(cd formal && python3.11 -I -B parallel.py --jobs 3)`. This builds a clean copy, matches the recorded per-module axiom reports and runs the kernel checker on every module. Adjust the job count to available memory.

For a short check of the last two arguments, run `(cd formal && python3.11 -I -B target.py Reciprocal ReciprocalExample RootExclusion)`. The eight modules include a consistency example for the centre records. The paper supplies the geometric inputs and the passage between the two arguments.

## Finite computations

For the profile tests and clauses in `cert/allcuts.py`, use Chapters 16 and 17 of the paper. They replace the working note named in the source comment.

* **Tree search.** The twelve-taxon run covers 37 binary tree shapes and 5,738,838 pivot orbits. The second run changes the final deletion algorithm and disables two shortcuts. Both use the same pivot and cover generation. The separate program `twelve/deletion_audit.py` compares all 5,843,045 deletion decisions on the three controls and one twelve-taxon shape.
* **Marked tables.** Two display tests agree at all 435 profile and tree boundaries, covering 98,433 templates. The 2,263 terminal tables meeting the multiplicity test each fail a deletion check. The template and contact generation are shared.
* **Profile coverage.** The default command also runs `orbits/burnside.py`. It counts 6,253 orbits by averaging fixed profile counts and verifies that the ledger contains each of the 5,693 retained orbits exactly once. This check is independent of the profile generator.

* **Fifteen taxa.** Chapter 16 treats sixteen profiles by hand. From the package root, `(cd fifteen && python3.11 -I -B compare.py --replay)` checks all 34 others using only incidence and connectivity after the preliminary structural lemmas. This needs a C++17 compiler.

* **Seven-character remainder.** The inventory has 5,693 distinct Boolean formulas. The ledger records their sizes, input and retained proof digests, and the checker verdicts. The retained refutations total 20,742,280,029 bytes. The package contains the generators, replay tools and receipts. The large proof streams are regenerated on demand. The formula audit compares exact failure positions on 84 assignments and one additional assignment per profile. It checks each regenerated formula against the proof ledger. It samples valuations. A separate direct search in `native/` uses additional structural arguments explained there.
* **Additional classifications.** The commands `python3.11 -I -B check.py --catalogues` and `python3.11 -I -B check.py --equality` test the two-block catalogues and regenerate the searches for the equality cases at six characters.

The certificate checkers are executables built from Lean sources. Their acceptance concerns the generated formulas. It is distinct from a Lean kernel proof of the encoding or of the whole theorem. In particular the mathematical reduction to the search domains, the coverage arguments, the generated clauses, and the hand proofs in [Chapters 18 to 24](Research-note.md#18-families-of-eight-or-more-characters) need independent scrutiny.
