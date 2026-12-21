# Erdős 963 · Finite thresholds and equality cases

**Tanmay Patil · Macedon · December 2026**  
**LEAN-VERIFIED** for the named formal statements. **EXACT COMPUTATION** for the finite enumerations. The general bounds use mathematical arguments together with those enumerations.

Given $n$ distinct real numbers, how many can always be chosen with all their subset sums different? Let $f(n)$ denote that guaranteed size. For [Erdős problem 963](https://www.erdosproblems.com/963), these results give $f(n)\ge\lfloor\log_2 n\rfloor$ through **511**. The all-size inequality remains open in this work.

A related sharp threshold is **41**. [Every 41 distinct real numbers contain eight whose 70 four-element sums are all different](Forty.md). There are [exactly 50 types of counterexamples of size 40](Fifty.md), including the integers 0 through 39. The unbounded searches are computer-assisted. Lean verifies the lower bound for real sets and the [equivalence of the integer and real questions](BalancedReal.lean).

## Exact values

| Input size | $f(n)$ | Reason |
|---|---:|---|
| 1 | 0 | The set can consist of zero |
| 2 to 3 | 1 | [Positive magnitudes](Table.md) |
| 4 to 7 | 2 | [Two distinct positive magnitudes](Table.md) |
| 8 to 13 | 3 | [Four positive magnitudes](Table.md) |
| 14 to 27 | 4 | [Seven positive magnitudes](Table.md) |
| 28 to 49 | 5 | [Fourteen positive magnitudes](Table.md) and a [24-point positive obstruction](Rigidity.md) |
| 50 to 91 | 6 | Same classification and the [seven-element construction](../erdos-963-seven/README.md) |
| 112 to 173 | 7 | [Odd-class bounds](Ranges511.md) and the [86-point example](Eight.md) |
| 256 to 329 | 8 | Same bounds and the [164-point example](Constructions.md) |

In addition, [the 41-point argument](Forty.md) gives $f(n)\ge9$ from 576 on. Combining it with [Paul Dyson’s external computation](https://github.com/pwdyson/erdos_1) gives $f(n)=9$ from 576 through 617. This archive does not replay Dyson’s search.

The [proposed sequence file](b401005.txt) lists every value through 91. Other intervals are omitted where these bounds do not give an exact value. For example, the guarantee of eight persists beyond 329, where the matching example runs out.

## What was checked

- **Eight distinct-sum generators.** Of the integers 1 through 91, omit 80, 84, 85, 89 and 90. The remaining 86 contain no dissociated eight. The [Lean theorem](Eight.lean) proves this is the unique maximum in that interval and gives real examples of every size through 173.
- **Nine generators.** In 1 through 170, 165 points always force nine. [Lean](NineUpper.lean) restricts all 164-point obstructions to five possibilities. [Exact computation](Constructions.md) verifies all five and gives the interval maxima through 191.
- **Equality at forty points.** [Lean](Fifty.lean) proves that sets containing zero in 0 through 46 have precisely 82 extremal placements, or 50 after reflection. The [unbounded calculation](Fifty.md) excludes any further types up to translation and nonzero scaling. [All fifty rows](fifty.txt) are available for direct inspection.
- **Equal-size subset sums.** There are [eight types](BalancedSets.md) of 22-point real sets avoiding seven elements with 35 distinct triple sums, up to translation and nonzero scaling. [Lean](Balanced.lean) verifies both directions inside the shifted 26-point interval. A separate argument shows every equality case occurs there after normalization.
- **Positive sets.** [The search](Cores.md) gives 76 types of 23 positive numbers avoiding a dissociated six. A positive set avoiding seven and containing one of these types has at most 45 members. Exactly six types attain 45 under this hypothesis.
- **The 19-point exclusion.** [Two free fives](TwoRows.md) settle a branch in [NoelSilva’s review question 2](https://github.com/sivouyair/erdos-963-dissociation/issues/1). The proof combines an unbounded [finite search](TwoRows.cc) with a [Lean counting argument](TwoRows.lean).
- **Eight groups of seventeen.** [A degree-three bound of 14](Degree.md) improves the bound of 20 in Note V, p. 6, and gives a separate exclusion of the uniform case on p. 13. The [Lean proof](Degree.lean) covers the count from the list conditions, the numerical table and the six-point congruence. The rest of the proposed proof at 512 needs separate verification.
- **Four residue classes.** [Lean](Stronger.lean) checks the arithmetic implications for the four counts. The [mathematical argument](Ranges511.md) giving the hypotheses uses exact computations. The combined guarantee through 511 has not been fully formalized.

## Reproduce the results

Download each archive into its own directory. Each contains its proof notes, necessary inputs, source code, checksums and replay instructions. The files displayed here are selected sources for reading. Run the checks inside the extracted archives. Some full replays take many hours.

| Package | Contents |
|---|---|
| [Cores](Erdos963-cores.zip) | Unbounded 23- and 24-point classifications, smaller thresholds and the sequence |
| [Equal-size sums](Erdos963-balanced.zip) | The threshold of 41, eight types for size 22, the interval Lean proofs and the [stronger range argument](Ranges511.md) |
| [Extremizers](Erdos963-fifty.zip) | All fifty 40-point types, the unbounded argument, the interval Lean proof and [kernel log](kernel.log) |
| [Eight](Erdos963-eight.zip) | Lean proof, deterministic generator for 443 modules and verification records |
| [Two rows](Erdos963-tworows.zip) | Independent argument for Note U, p. 9, with the search and Lean proof |
| [Degree lists](Erdos963-degree.zip) | Upper bounds on common signed sums and an exclusion of the uniform split |
| [Constructions](Erdos963-constructions.zip) | Nine-element Lean bound, enumeration programs, recorded rows and cross-checks |

The [earlier seven record](../erdos-963-seven/README.md) supplies the example at 91. [SHA256SUMS](SHA256SUMS) covers the downloads and reading copies.

## Context and credit

[Fabian Arevalo](https://fabianarevalo.com/dissociated-subsets) gave the 24-point construction and credits BAKKAOUI for the 13-point one. [NoelSilva's draft AE](https://github.com/sivouyair/erdos-963-dissociation/blob/main/audit/AE/Erdos963_AE.pdf) already proposes stronger numerical ranges and provided several of the residue and degree arguments used here. See also the earlier [Note S](https://github.com/sivouyair/erdos-963-dissociation/blob/main/audit/S/Erdos963_NotaS.pdf) and [supplement AQ](https://github.com/sivouyair/erdos-963-dissociation/tree/main/audit/AQ) for related results. These records document classifications, proofs and checks without claiming priority or peer review.

Tanmay Patil directed the research. OpenAI Codex produced the proofs, software and notes. See the [AI-use disclosure](../../AI_USE_DISCLOSURE.md). Code is licensed under MIT and text under CC BY 4.0.
