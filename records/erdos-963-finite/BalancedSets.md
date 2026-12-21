# Eight extremal sets for equal-size subset sums

> Reading copy from [Erdos963-balanced.zip](Erdos963-balanced.zip). Code links to the archive refer to files inside it. Run the reproduction commands in the extracted directory.

**Tanmay Patil · Macedon · December 2026**  
A computer-assisted classification related to [Erdős problem 963](https://www.erdosproblems.com/963).

Call a finite set *free* if two subsets with equal size and equal sum are always identical. Equivalently, there is no nonzero relation with coefficients in $\{-1,0,1\}$ whose coefficients add to zero. The property is invariant under translation and nonzero scaling. To check a set of size $m$, it suffices to compare subsets of size $\lfloor m/2\rfloor$. Cancel common terms of any collision, then pad both sides by the same unused elements.

**Classification.** Exactly eight types of 22-element real sets contain no free seven, up to translation and nonzero scaling. Each row below describes the integers from 0 to the indicated endpoint with the listed holes removed. In particular every set of **23** distinct real numbers contains a seven-element subset with 35 different triple sums.

| Endpoint | Holes |
|---:|---|
| 21 | None |
| 23 | 2, 21 |
| 24 | 2, 21, 22 |
| 24 | 2, 12, 22 |
| 25 | 2, 6, 22, 24 |
| 25 | 2, 3, 22, 23 |
| 24 | 1, 21, 23 |
| 24 | 1, 12, 23 |

The [full rows](shapes.txt) are normalized to minimum zero and gcd one. Each uses the lexicographically earlier of the two orientations. The 23-point guarantee also appears in [NoelSilva's draft AE, part U](https://github.com/sivouyair/erdos-963-dissociation/blob/main/audit/AE/Erdos963_AE.pdf), which motivated this work. Here the goal is to determine **all** equality cases. We use a different search for the small families and give a separate bounded Lean verification. No priority claim is made.

The [second note](Ranges511.md) uses the classification in a proof of the inequality $f(n)\ge\lfloor\log_2 n\rfloor$ through 511. That deduction also uses a separate 23-point computation about unrestricted subset sums. Do not confuse 23 points in that result with 23 points in this one.

A [further calculation](Forty.md) gives the next exact threshold. Every 41 distinct real numbers contain eight with all 70 four-term sums different, and 40 need not suffice.

## What Lean proves

For a set of seven integers from 256 to 281, the sum of $j$ elements belongs to $[256j,256j+175]$. The intervals are disjoint. Thus on these sets, free and dissociated coincide. Subtracting 256 from each entry preserves equal-size sum comparisons.

[BalancedUpper.lean](BalancedUpper.lean) proves that at least 22 points in that interval with no free seven must have exactly four omissions and that those omissions appear in a specific list. It checks 50 free sevens and 191 branching claims. At each step one must hit every remaining seven by an omission. Rows disjoint outside the points committed present require different omissions. [Balanced.lean](Balanced.lean) proves the converse for all 23 placements by tracking signed differences of chosen entries. If a candidate is such a difference, adding it causes a subset-sum collision. The Boolean search has a soundness proof, and its 744,541 nonempty states are split across six modules checked by the kernel. The final theorem is **Balanced.classification**.

The proof that every real example reduces to this small interval uses ordinary exact computations and the arguments below. Lean covers the finite interval, the [transfer of the forcing question between reals and integers](BalancedReal.lean), and the [last numerical implications](Stronger.lean) of the second note. The transfer does not bound the diameter of the integer model.

## Reduction to two sides

First work with integers. Translate by a minimum and divide by the gcd of differences. Both parity classes are nonempty. A free set of one parity stays free when one point of the other parity is appended. Indeed a balanced relation must omit that point by reduction modulo two.

Any five contain a free four. For four ordered distinct points the only possible equality of pair sums is between the outer pair and the inner pair. Among five ordered points the fours obtained by deleting the first or second point cannot both have that equality.

Any eight contain a free five. Here are details of the small step, also used in the second note. A seven-set without a free five must have sides of sizes four and three. Translate the four to $0,p,q,p+q$ with $0<p<q$. Any two points of the other side either have distance $p$ or $q$, or sum to $p+q$. Indeed append them to a triple of the four. A balanced collision on five uses two pairs, and must use both new points. If the distance avoids $p,q$, take a diagonal of length different from that distance. The two diagonals have distinct lengths $p+q$ and $q-p$. The triples containing the chosen diagonal have only its pair sum in common.

If no such pair sums to $p+q$, the three points form an arithmetic progression of step $p$ with $q=2p$. They form a free five with $0,p+q$, a contradiction. Otherwise center the four at zero and write the centered pair as $\pm r$. Their distances to the third point are $p$ or $q$. If different, the third point has magnitude $(p+q)/2$ or $(q-p)/2$, placing it among the original four. Hence the third point is zero. The seven are symmetric. Deleting two different interior elements in turn from an eight-set without a free five would give symmetric sets with the same extremes and thus the same total, which is impossible.

The search below proves that 13 integers without a free six form an arithmetic progression. The same deletion argument rules out 14. In a 22-set without a free seven, each side therefore has at most 13 entries. Reflect or translate as needed to write the larger side as $2gW$, where $W$ has minimum zero and gcd one, and the other side as odd integers $B$. The three sizes are $13+9$, $12+10$, $11+11$.

## Generating every possible larger side

[affine.cc](Erdos963-balanced.zip) scans $W$ in increasing order, greedily retaining a point when the retained set stays free. With at most four retained points, a rejection can only be the sum of two larger entries of a triple minus its smallest. This gives at most $4+\binom43=8$ points. Hence for nine or more points without a free six, the retained points are precisely five. Write them as $x_0<\cdots<x_4$.

A rejection has to participate in a balanced relation with previously retained points. Cancelling common terms leaves two pairs or two triples. This gives ten slots $x_j+x_k-x_i$ for $i<j<k$ and four further slots, one of which has two alternatives.

$$
\begin{aligned}
&x_4+x_2+x_3-x_0-x_1,\qquad x_4+x_1+x_3-x_0-x_2,\\
&x_1+x_2+x_3-x_4-x_0,\qquad x_4\pm(x_0+x_3-x_1-x_2).
\end{aligned}
$$

Indeed the rejection exceeds every used entry. If $x_4$ has negative sign, the other negative term must be $x_0$. If it has positive sign, the difference of the two pairs of the other four entries must be positive. In the last slot at most one sign works. The number of patterns at size $m$ is $\binom{14}{m-5}+\binom{13}{m-6}$, including the sign choice only where present.

Initially the five coordinates are formal variables. For each pattern, test every six for a balanced collision. Sixes containing just one extra and all five retained points have their defining collision already. If a six has none identically, a successful specialization must satisfy one of 45 disjoint-pair equalities or ten complementary-triple equalities. The program restricts to each such kernel. A nonzero constraint lowers dimension. Store equations as primitive reduced integer rows and reuse identical spaces within the pattern.

The tests discard repeated labels, a dependent retained five, or an equation whose suffix sums do not have both signs. For the last test, express the equation as a linear combination of the positive consecutive gaps. A primitive nonzero equation with all coefficients of magnitude at most one also contradicts freedom of the retained five. At rank three the order is fixed up to reflection and translation and can be checked. Every equation has coefficient sum zero, so rank four would identify all five entries.

[parse.py](Erdos963-balanced.zip) reconstructs the surviving labels from the nullspaces, removing the common translation. At sizes 11 to 13 they have one or two remaining parameters. The one-parameter rows are normalized by gcd and reflection. Plane rows are identified by writing their points relative to each ordered triangle of largest area and taking the lexicographically least result after clearing common denominators. Dropping order constraints on planes only enlarges the search.

| Size | Patterns | Distinct one-parameter rows | Distinct planes |
|---:|---:|---:|---:|
| 11 | 4,290 | 178 | 9 |
| 12 | 5,148 | 24 | 2 |
| 13 | 4,719 | 1 | 0 |

## Joining the sides

For a free five $Q$ of $W$, let $D_j(Q)$ consist of the signed sums on $Q$ whose coefficients sum to $j$. For $x<y$ in $B$ a balanced dependence on $2gQ\cup\{x,y\}$ must use both odd entries. Hence, for **each** $Q$,

$$
d=\frac{y-x}{2g}\in D_0(Q)
\quad\text{or}\quad s=\frac{y+x}{2g}\in D_2(Q).
$$

Use $\Delta$ for the intersection of the positive $D_0$ lists and $\Sigma$ for the intersection of the $D_2$ lists. [join.py](Erdos963-balanced.zip) computes which fives each candidate covers, as a bit mask.

**Mixed pairs.** If neither value is common, both must occur somewhere. Hence the endpoints divided by $g$ are the integers $s-d,s+d$. By comparison with one endpoint all other elements of $B$ are divisible by $g$, so primitivity gives $g=1$. [cliques.py](Erdos963-balanced.zip) forms the graph of all mixed edges with odd endpoints. It supplements each vertex's neighbors by $x\pm 2\Delta$ and $2\Sigma-x$. Starting from each mixed edge, intersect the neighbor lists recursively to find every possible set of the required size.

**Common pairs only.** Put $t=\max(B)/g$. Every other element divided by $g$ must have form $t-2d$ with $d\in\Delta$ or $2s-t$ with $s\in\Sigma$. Enumerate distinct choices of these terms. For each pair of terms the difference or sum condition is constant and the other depends linearly on $t$. If a constant condition fails, the remaining one gives a finite list of integer values of $t$. The same divisibility argument forces $g=1$.

If every constant condition holds, [verify.py](Erdos963-balanced.zip) finds seven labels among $2W$ and the selected terms whose triple sums are formally distinct as functions of $t$. Equating any two of them gives all possible exceptional rational values. For each one, clear the denominator and check oddness and distinctness. In every branch test the resulting integer sets for a free seven. The test builds sets with different pair and triple sums, as both are necessary.

## Why a bounded plane check suffices

Each plane is written in an integer coordinate box $[0,w]\times[0,h]$ by using a basis of differences whose determinant has the gcd of all two-by-two difference minors. The program checks after transformation that the minor gcd is one. The difference vectors therefore generate $\mathbb Z^2$ by the determinant identity, since any determinant times either coordinate vector is an integer combination of its two rows. Consequently any primitive integer projection after translation has coprime integer coefficients $u,v$. Negate both if needed so $u>0$. A zero coefficient alone cannot give distinct values in the recorded boxes.

Check all $1\le u\le24h$, $|v|\le24w$. Outside that box any equality between forms with the same coefficient sum and combined absolute coefficient sum at most 48 holds only if it is an identity on the plane. Indeed the difference vector $(p,q)$ has $|p|\le24w$ and $|q|\le24h$, whereas a nonzero vector perpendicular to $(u,v)$ is an integer multiple of $(v,-u)$.

All the graph tests fit this bound. Each difference or sum on a five uses at most four entries. Mixed vertices use at most eight, and their neighbors at most sixteen. Testing a pair uses at most $16+16+8=40$. A forced common-pair parameter uses at most twelve, so each vertex uses at most twenty and a pair test at most $20+20+8=48$. In the projected coordinates these tests compare forms of equal degree, since each vertex has degree two. Parities depend only on $u,v$ modulo two. The program uses one projection outside the box per nonzero parity pattern. It permits either orientation for every common difference in the maximum argument and drops the maximum-order test there. No generic case reaches the unrestricted rational branch or even yields a candidate set. Thus no larger comparison needs this cutoff.

## Final checks

There are 53, 563 and 3,190 candidate sets before the final seven test, for larger side 13, 12 and 11 respectively. The surviving shape counts are 2, 2 and 4. [local.py](Erdos963-balanced.zip) separately examines every seven of the 26-point interval. It finds 94 free sevens and 23 allowable placements of 22 entries. [compare.py](Erdos963-balanced.zip) checks agreement after reflection, scaling and translation.

For 23 elements, delete two different interior entries in turn and scale both resulting sets to the same endpoints zero and one. The eight shapes give eleven oriented rows. Just two unions of rows have size 23. Each contains an explicit free seven, recorded in [the comparison log](compare.log).

Finally, for a finite real set, choose a rational basis of the vector space spanned by its elements over the rationals. Approximate the basis elements by rationals with errors tending to zero. This preserves every rational linear equality and, eventually, the strict order on the finite set. Clearing denominators gives integer configurations with all original balanced collisions. Normalize the extremes to zero and one. An infinite subsequence has the same row, so taking limits gives that row for the original set as well.

## Reproduction and attribution

Check the archive with **shasum -a 256 -c SHA256SUMS**. Use **sh recompute.sh** for the unbounded calculations and the independent interval search. This requires Python 3.9 or newer with assertions enabled and Clang with C++17 and undefined-behavior checking. A fresh temporary directory holds the output. Use **sh replay.sh** for the Lean modules with Lean 4.33.1 and the pinned Mathlib revision. The generated proof sources are included in full. No Python or C++ output is trusted by Lean.

The parity split, degree lists, mixed-pair idea and four-class method build on NoelSilva's draft cited above, especially parts S to U. The increasing greedy search, the reduction to finitely many plane projections, the enumeration of 22-point equality cases, and the Lean interval certificate are the work presented here. Tanmay Patil directed the project. OpenAI Codex produced the proofs, code and text. Code is under MIT and text under CC BY 4.0.
