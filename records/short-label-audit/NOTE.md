**Status: EXACT COMPUTATION and INDEPENDENT CROSS-VALIDATION**

# What a repair proves

Use unit Levenshtein distance on length-seven strings from a four-symbol alphabet. An insertion, deletion or substitution costs one. A valid list has minimum pair distance at least five. If a reading were within two edits of two distinct labels, the triangle inequality would put those labels at distance at most four. This gives unique decoding within two edits. Additional errors can make an incorrect label appear plausible.

## Engineering checks

A conflict joins two labels at distance at most four. A repair retains a set with no conflict. The [certificate verifier](toolkit/verify_repair.py) first checks the retained set. It then checks an upper bound on how many labels any repair can retain. A branch either takes one label and removes all its neighbors or excludes that label. Every feasible subset falls in one branch. At a leaf, a partition into groups of mutually conflicting labels lets each group contribute at most one. The [28-entry example](toolkit/repair-example.json) needs just eight disjoint pairs for the upper bound. The result is specific to the input list and permits ties.

**EXACT COMPUTATION.** For each of the two 20-label reference lists, the [stress test](VALIDATION.md) inserts each of the $4^7-20=16{,}364$ possible outside labels once. The position cycles across cases. There are 32,728 tests, with at least three conflicts per inserted label. Deleting one original would leave at least two of those conflicts. Deleting the inserted label restores the original list, so the one-deletion repair is unique in each test. The [log](logs/repair-stress.txt) lists the distributions.

**INDEPENDENT CROSS-VALIDATION.** Python checked each exported browser-algorithm certificate by an alternative pair test. Equal-length strings can have distance at most four only by deleting $k$ characters on each side and allowing at most $4-2k$ substitutions, for $k=0,1,2$. Conversely every such alignment gives a path of length at most four. The [separate decoder test](toolkit/verification.txt) compares outputs for all $4^5+4^6+4^7+4^8+4^9=349{,}184$ candidate readings per reference. Lengths outside that range already cost more than two edits. All tests are synthetic.

## A separate restriction on larger solutions

**EXACT COMPUTATION.** Fix one of the [two reference sets](replacement/audit/controls.txt) or any image obtained by applying the same alphabet permutation and optional reversal to every word. An admissible 20-set sharing eight or more words with that reference equals it. An admissible 21-set shares at most six. Thus a search that keeps seven words of a fixed reference can never reach 21. This is a necessary restriction, with no claim that six is attainable.

**INDEPENDENT CROSS-VALIDATION.** The primary enumeration fixes the exact intersection and searches for compatible outsiders. The second implementation fixes a subset and uses a different distance calculation and traversal. Across the two references, it covers 251,940 eight-subsets and 155,040 seven-subsets before symmetry reduction. The [derivation, earlier work and transcripts](replacement/replace/README.md) specify the reduction and the separate audit of the counts. The results do not depend on any assumed classification of the other solutions.

Both sets of checks use separate implementations under the same AI-assisted project. Independent human review and Lean verification have not been performed. See [credit and licenses](NOTICE.md) and [how to reproduce the evidence](VERIFICATION.md).
