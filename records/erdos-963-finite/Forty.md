# Every 41 real numbers contain eight with 70 distinct four-term sums

> Reading copy from [Erdos963-balanced.zip](Erdos963-balanced.zip). Code links to the archive refer to files inside it. Run the reproduction commands in the extracted directory.

**Tanmay Patil · Macedon · December 2026**

The threshold **41 is sharp**. The integers 0 through 39 contain no such eight. All sums here use different members of a set, each at most once. Two different four-element subsets can overlap.

The upper bound for arbitrary reals is a computer-assisted proof. The [Lean proof](Forty.lean) covers sharpness in the integer interval. Its statement **Balanced.Forty.narrow** excludes a free eight in any interval of 40 consecutive integers. The theorem **Balanced.Forty.upper** gives a free eight in 0 through 40. The [transfer proof](BalancedReal.lean) proves the lower bound **Balanced.real_lower** over the reals, and **Balanced.real_iff_integer** for the forcing question at every pair of cardinalities. The [numerical Lean proof](NinthCounts.lean) relates to the application at the end.

In the terminology of the [companion note](BalancedSets.md), a set is free if distinct subsets of the same size have different sums. For eight elements this is equivalent to the 70 four-element sums being distinct, by cancellation and padding. The distinction between equal-size comparisons and arbitrary subset sums matters for [Erdős 963](https://www.erdosproblems.com/963). A witness for the present theorem need not be dissociated.

## The larger parity class

Suppose a 41-element set contains no free eight. It suffices to consider integer sets. In the formal proof, apply a common scale and round using two dilations whose fractional parts fall in the same thirds for every subset sum. Their difference is additive on these sums and strictly increasing on the finite list. A free subset of the image pulls back to a free subset of the original set. The converse uses the usual embedding of integers into reals. Translate and divide by the gcd of the differences to get a primitive integer set. Both parity classes are nonempty. Appending any point of the opposite class extends a free seven to a free eight. Hence both classes have size at most 22.

The larger class, translated and scaled, is one of the following. Reflections are identified.

| Larger side | Smaller side | Types of the normalized larger side | Largest diameter |
|---:|---:|---:|---:|
| 22 | 19 | 8 | 25 |
| 21 | 20 | 223 | 27 |

The first row is the result proved in the companion note. For the second row apply exactly the same search to 21 elements with no free seven. Now the larger side of **that** split has size 13, 12 or 11, and the other side must have 8, 9 or 10 entries respectively. The threshold in the clique test is the only change. The arithmetic bound of 48 on the combined absolute coefficients does not depend on the clique size. The generic projections give no candidates in this case either.

| Split of 21 | Candidates before the final test | Types left |
|---|---:|---:|
| 13 + 8 | 227 | 20 |
| 12 + 9 | 2,476 | 64 |
| 11 + 10 | 14,407 | 139 |

The [unbounded search](Erdos963-balanced.zip) produces [these 223 rows](shapes21.txt) and [the previous eight](shapes22.txt). Independently, [finite.cc](Erdos963-balanced.zip) tests each of the $\binom{28}7$ sevens inside 0 through 27 directly by triple sums. It finds 640 free sevens. Trying every six or seven omissions gives 45 placements of size 22 and 1,740 of size 21, yielding exactly the same two lists after normalization. This last check establishes agreement inside the interval. The unbounded search is needed to exclude further types outside it.

## Bounding the smaller side without guessing a height

Write the normalized set as the union of $2gW$ and a set $B$ of $k$ odd integers, with $g$ a positive integer and $W$ one of the two lists above. The set $W$ starts at zero and has gcd one. Put $H=\max W$. A free six $Q$ in $W$ exists since $|W|>13$. As before $D_j(Q)$ consists of signed sums on $Q$ with coefficient sum $j$.

For distinct $x,y$ in $B$, any balanced relation on the eight entries of $2gQ\cup\{x,y\}$ must use both odd entries. Consequently every such $Q$ requires
$$
\frac{x-y}{2g}\in D_0(Q)\quad\text{or}\quad \frac{x+y}{2g}\in D_2(Q).
$$
Let $\Delta$ be the intersection of all positive $D_0$ lists and $\Sigma$ the intersection of all $D_2$ lists. Both programs check
$$
|\Delta|<k-1,\qquad |\Sigma|<k-1
$$
for every larger side. Every value in a $D_0$ list has magnitude at most $3H$, and the corresponding bound for $D_2$ is $4H$.

Fix an element of $B$ and write $t$ for its value divided by $g$. Comparing to this element in one free-six row shows that every element of $B/g$ can be written $\varepsilon t+2a$ with $\varepsilon=\pm1$, $a$ an integer and $|a|\le4H$. Here we also allow the pivot itself with $a=0$.

For a pair of these forms, one of the two tests is constant in $t$. Suppose every constant test works on every row. If all signs agree, the $k$ different offsets have at least $k-1$ positive distances, all in $\Delta$. If both signs occur, take all sums of one offset of either sign with one of the other. The two sets of offsets have total size $k$, so there are at least $k-1$ distinct sums, all in $\Sigma$. Both possibilities are excluded.

Thus for some pair on some row the constant test fails. The other test sets $\pm t+a\pm b$ equal to a row entry. It follows that $t$ is an integer with $|t|\le12H$. All elements are now divisible by $g$, so primitivity forces $g=1$. Every odd entry has magnitude at most $12H+8H=20H$.

## Two checks of the join

1. [join41.cc](Erdos963-balanced.zip) uses a bitset for each degree. On adjoining $x$, the new list at $j$ is the union of the old list, the old list at $j-1$ shifted by $x$, and the old list at $j+1$ shifted by $-x$. The radius 192 exceeds $6\cdot27$. For each positive difference, intersect the sum lists over all rows that lack that difference. This determines the graph on **all odd integers** in $[-20H,20H]$. A completion is a clique of size $k$. The program tries each last vertex and intersects the remaining vertices with its neighbors, pruning only when too few remain.
2. [paircheck.py](Erdos963-balanced.zip) instead lists the signed sums explicitly. Degree zero uses differences of one, two or three entries on each side. Degree two uses two against zero, three against one, or four against two. The program branches first on pairs that need both types of test. It treats sets without such pairs by writing every vertex in terms of the maximum as in the first note. Every constant-only branch forces an integer value or is impossible. Four normalized candidates come from this latter calculation. The two programs agree on every normalized candidate.

| Larger side | Cliques before normalization | Normalized candidate sets | Sets surviving |
|---:|---:|---:|---:|
| 22 | 15,418 | 8,431 | 0 |
| 21 | 939,427 | 601,984 | 0 |

For each normalized candidate the C++ checker finds a row of [bank.txt](bank.txt) contained in the candidate. It first verifies every row by evaluating its 70 four-term sums and testing distinctness directly. Thus the bank need not be an exhaustive list of free eights. The [C++ output](join41.log) and [comparison log](paircheck.log) record the results. This proves the upper bound.

## Sharpness

To test a hypothetical free eight in 0 through 39, translate its least entry to zero. [The direct check](finite.log) tests all $\binom{39}7=15,380,937$ possibilities. Each has a repeated four-term sum. The row $0,1,2,10,19,34,37,40$ has 70 different sums.

The independent Lean proof translates the maximum to 199. In the interval 160 through 199, equal subset sums on an eight-set must use the same number of terms. Otherwise one can pass to the two complements if needed, so the shorter side has at most four terms. For $j\le4$ one has $199j<160(j+1)$. A signed-difference search, which starts with the maximum already selected, rules out the eight-set in 408,796 nonempty states. The [certificate](FortyCertificate.lean) and its four supporting modules use ordinary kernel evaluation.

## An application to unrestricted subset sums

The [four-class argument](Ranges511.md) gave at most 127 positive reals in a set with no dissociated eight. We now give a short bound of 160 positive **odd** integers with no dissociated nine. The degree and parity conventions are those of that note.

As before choose signs giving residue 1 modulo four and take the cyclic classes $A,B,C,D$ of sizes $a,b,c,d$ in residues $r,-3r,9r,5r$ modulo 16. A free nine inside a class would be dissociated. Its two parity sides therefore have at most 40 entries each. In particular $a\le80$.

- If $a\ge41$, take a free eight in $A$. Each member of $C$ must be of degree $-7$ on these eight by reduction modulo 16. Hence $c\le8$.
- If $a\ge63$, both parity sides of $A$ have at least 23 entries, so each contains a free seven. A member of $D$ requires degree five on every free eight in $A$. Its normalized degree-five parity selects a side. On appending a point of the other side to a fixed free seven, the appended point must be omitted. There are at most $\binom75+7=28$ degree-five values on each seven. Thus $d\le56$.
- If $a\ge73$, both sides have at least 33 entries. Each contains two free sevens of different totals. Indeed the two sides of its own split have at most 22 points each, the larger at least 17 and the smaller at least eleven. Take a free six in the larger and append two different members of the smaller in turn. A point of $C$ would require degree $-7$ on an eight. As in the previous paragraph its parity selects a side. It would equal the negative total of every free seven there, which is impossible. Thus $c=0$.

Rotating the three bounds gives a total of at most 160. If every class has size at most 72, opposite pairs each have total at most 80. Otherwise take $a\ge73$. Then $c=0$, $d\le56$, $b\le62$ since $b\ge63$ would force $a\le56$. If either $b$ or $d$ exceeds 40 the other is at most eight. These inequalities give the same total bound. [NinthCounts.lean](NinthCounts.lean) verifies the arithmetic.

Any primitive positive integer set without a dissociated nine therefore has at most $127+160=287$ members. A dissociated eight among its evens would extend by an odd. Rational approximation and the reduction to positive magnitudes give **$f(n)\ge9$ for $n\ge576$**. [NoelSilva's edition AE, part V](https://github.com/sivouyair/erdos-963-dissociation/blob/main/audit/AE/Erdos963_AE.pdf) proposes a stronger numerical result using a longer argument. Its preliminary eight-point threshold from splitting was 45. The exact threshold above is for equal-size comparisons.

An external computation gives a matching example over a short range. [Paul Dyson's exhaustive search](https://github.com/pwdyson/erdos_1), recorded in [OEIS A276661](https://oeis.org/A276661), finds that 309 is the smallest maximum of ten distinct positive integers with all their subset sums different. Consequently 1 through 308, their negatives and zero have no dissociated ten. With this external input, **$f(n)=9$ for $576\le n\le617$**. The ten-point search is not reverified in this archive.

## Reproduction

Use **sh recompute.sh** and **sh replay.sh** as described in the [first note](BalancedSets.md). The former rebuilds the two shape lists and both joining calculations. Its temporary output includes the large candidate sets used for the exact comparison. The archive stores the witness bank and logs in place of the regenerated candidate sets.

Tanmay Patil directed this work. OpenAI Codex produced the code, proofs and notes. The provenance of the underlying methods is given in the companion notes. No priority or peer-review claim is made.
