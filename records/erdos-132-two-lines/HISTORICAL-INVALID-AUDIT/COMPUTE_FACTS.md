# Computational facts — finite instance of the manuscript

Raw enumeration output (exact integer arithmetic on squared distances,
brute force over all unordered pairs). No interpretive claims are made here;
these are counts to check the manuscript against.

**Instance.** 212 points: two rows of 106 unit-spaced points,
$\{0,\dots,105\}\times\{0\}$ and $\{0,\dots,105\}\times\{\sqrt{105}\}$
(squared height $105$).

**Counts.**

- Total unordered pairs: $\binom{212}{2} = 22{,}366$.
- Horizontal distance list size: 105. Cross-row distance list size: 106.
- Lengths appearing in both lists (shared lengths): exactly
  $\{11, 13, 19, 53\}$, with multiplicities:
  - $d = 11$: 394
  - $d = 13$: 382
  - $d = 19$: 354
  - $d = 53$: 214
- Largest multiplicity among all non-shared lengths: 210.
- Rare distances (realized distances with multiplicity $\le 212$): **203**.
- Distinct realized distances: **207**.
