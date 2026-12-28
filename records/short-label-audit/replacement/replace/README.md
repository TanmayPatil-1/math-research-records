# A different solution must replace most of a known code

[EXACT_COMPUTE_VERIFIED] Both results concern length-seven words over four symbols with pairwise unit Levenshtein distance at least five. The two reference sets A and B are listed in [controls.txt](../audit/controls.txt). A is a canonical form of [Abraham Yeung's example](https://abrahamyeung.com/edit-codes/codes/edit4_n7_d5_size20.txt). B was found in a local symmetric search. The same two symmetry classes were reported on the public problem board. We claim no priority for these examples.

* **Twenty words.** A 20-word solution sharing at least eight words with A must equal A. The same holds for B.
* **Twenty-one words.** A 21-word solution can share **at most six** words with A, and at most six with B. Starting with either reference, one would have to discard at least 14 of its 20 entries and add at least 15.

Both statements extend to all 24 distinct images of the two sets under common alphabet permutations and reversal. They also apply in the presence of *any* other restrictions on the new words. No further restrictions were imposed here. The six is a necessary upper bound on overlap. Whether a 21-word solution exists at all remains unresolved.

[Public desk note 20981](https://lefttosolve.com/api/desk/board?problem=dna-edit-distance-codes-short&since=0) earlier reported testing exchanges through nine removed words, ruling out overlap of 11 or more for these examples. The search here regenerates the cases. It does not rely on that report.

## Replay

From the archive root, `python3 -IB replace/check.py` checks the saved results, the integrity manifest, pair distances, reference orbits, subset counts and exact sums of candidate pool sizes. This is a separate audit of the evidence. The following commands actually rerun all branches, with no transcript as an input.

```sh
set -e
sh replace/build.sh
sh replace/offline.sh
sh replace/build7.sh
sh replace/offline7.sh
```

Each command pair proves its own result. They need a C++20 compiler capable of static linking and Docker with the image in the scripts already present. Build on the same machine because of `-march=native`. Never disable assertions. Each sandbox is read-only with no network, one CPU, 2 GiB memory and a 600-second timeout. Measured times include starting and stopping the container. Hardware affects runtime.

| Target | Build | Offline run | Primary transcript | Alternative transcript |
| --- | ---: | ---: | --- | --- |
| Uniqueness from eight in a 20-word solution | 6.651 s | 114.794 s | [exact overlap](../logs/replace-offline.txt) | [all completions](../logs/expand-all.txt) |
| Exclusion from seven in a 21-word solution | 4.781 s | 420.925 s | [exact overlap](../logs/replace-seven-offline.txt) | [seven retained](../logs/expand7-all.txt) |

For the alternative traversals run `sh replace/crosscheck.sh`. They took 166.773 and 262.498 seconds natively after compilation. They are outside the timed primary runs. All programs use integer operations for the mathematical checks.

## Proof

A common letter permutation and reversal preserve unit edit distance. Transposing any proposed intersection with a transformed reference back by the inverse operation proves the reduction to A and B. Each reference has a stabilizer of order four among the 48 operations. Its orbit therefore has size 12. The two orbits are disjoint. The full verification of these statements here requires only testing the 48 operations. No classification of symmetric codes is needed.

Fix a reference $C$ of size 20. For a target solution $S$, put $R=C\cap S$. The primary searches loop over **every size** of $R$ from the threshold through 20. They represent $R$ by a twenty-bit mask and keep the smallest mask among its four stabilizer images. The permitted outside pool is exactly
$$
P_R=\{w\notin C:\ \mathrm{dist}(w,v)\ge5\ \text{for every }v\in R\}.
$$
A completion to size $m$ exists precisely when $P_R$ has a clique of size $m-|R|$ in the distance-at-least-five graph. No word of $C\setminus R$ belongs in this case. A solution containing any such word occurs at a larger intersection.

The primary graph [uses dynamic programming](../symmetry/review.hpp) and simultaneous symbol relabeling to reduce the left argument to 715 possibilities. The [size-20 solver](choose.cpp) packs the induced graph and the [size-21 solver](fast.cpp) also orders the vertices by repeated removal of a vertex of lowest remaining degree. The ordering affects speed only. At any node needing $h$ further vertices, greedily remove $h-1$ independent sets. If at most $h-i$ vertices remain before choosing class $i$ (or too few remain while forming it), the existing classes and remaining vertices together cannot supply $h$. Otherwise a clique of size $h$ must include an uncolored vertex. Branch over its first such vertex in the specified order. Delete that vertex from the remaining list and intersect the list with its neighborhood. This assigns every possible clique to one branch. An empty target checks the chosen rows directly.

The size-20 search found exactly the reference in each case, with intersection 20. It screened every possible further addition to each. The size-21 search independently tested intersections 7 through 20 and found no completions.

## Coverage totals and alternative checks

| Reference | Retained | Raw subsets | Orbits | Outside candidate visits | Largest outside pool |
| --- | ---: | ---: | ---: | ---: | ---: |
| A | 8 | 125,970 | 31,650 | 10,846,190 | 946 |
| B | 8 | 125,970 | 31,550 | 9,900,224 | 1,036 |
| A | 7 | 77,520 | 19,380 | 11,690,836 | 1,463 |
| B | 7 | 77,520 | 19,380 | 10,866,560 | 1,482 |

These are visits across different subsets. A word can occur many times.

The alternative implementations build the [graph by a bit-parallel edit recurrence](../symmetry/graph.hpp), reverse the reference indexing, mark every covered subset explicitly and branch in reverse greedy coloring order. The [eight-word test](expand.cpp) fixes eight words and **allows all twelve remaining reference words back in**. It counts exactly one completion per start and checks it uses no outsider. This handles every overlap of at least eight. Any 21-set sharing eight words would have two distinct 20-subsets sharing those eight, which is impossible. The [seven-word test](expand7.cpp) can therefore restrict its other 14 words to outsiders. It uses a different vertex order. It finds no completion.

The [Python audit](check.py) checks the total number of available outsiders independently. For an outside word $w$, let $M_w$ be the reference indices compatible with it. Distances below five can occur with zero gaps, one deletion on each side and at most two mismatches, or two deletions on each side and five matches. The script tests these by fixed matches, the best shifted interval in either direction, and intersections of the sets of five-symbol subsequences.

For a stabilizer element $g$, the fixed subsets within $M$ are unions of entire cycles of $g$ contained in $M$. Their size generating polynomial is
$$
F(g,M)=\prod_{D\text{ a cycle of }g,\ D\subseteq M}(1+x^{|D|}).
$$
The coefficient of $x^k$ in the average over $g$ of $F(g,C)$ gives the number of subset orbits. The corresponding coefficient in the average of $\sum_{w\notin C}F(g,M_w)$ gives the **sum of pool sizes over orbit representatives**. This follows by summing the pool size over fixed subsets first. That weight is constant on each orbit, and each orbit of subsets contributes total stabilizer multiplicity four. The audit compares both coefficients at every size used and compares the maximum pool sizes to the separate traversal, accounting for the twelve reference words at size eight.

These results are computational and AI-assisted. The two implementations share the same underlying mathematics. Independent human review remains open.
