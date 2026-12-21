# All 45-point obstructions containing a scaled initial segment

**Computer-assisted proof for review.** This result uses two Python programs. The Lean theorems in this directory cover the 45-point example, its uniqueness in the interval through 47, and the real examples through size 91.

Write $[n]=\{1,\ldots,n\}$. A set is *dissociated* when all subset sums are different. An *obstruction* here means a set with no dissociated seven. Its members are distinct and positive.

**Proposition.** Let a real obstruction $A$ contain $u[20]$ for some $u>0$. If $|A|\ge45$, then $|A|=45$. Up to scaling there are exactly six possibilities. Each row gives the largest element and the values to delete from the interval ending there.

| Row | Largest | Delete |
|---|---:|---|
| A | 47 | 40, 45 |
| B | 51 | 38, 41, 44, 47, 49, 50 |
| C | 51 | 39, 43, 44, 46, 49, 50 |
| D | 51 | 41, 42, 43, 44, 47, 50 |
| E | 51 | 41, 42, 43, 47, 48, 50 |
| F | 53 | 41, 43, 44, 45, 46, 49, 50, 52 |

More precisely, after dividing by $u$ we have one of A–F or one half of C–F. If the seed is instead $u([21]\cup\{24,25,27\})$, all six full rows work and none of the halves do, since they lack 27. This includes the case of extending [Fabian Arevalo's 24-point example](https://fabianarevalo.com/dissociated-subsets).

## Proof

Normalize $u=1$. Write $C=[20]$. For a dissociated tuple $D$ let $\Delta(D)$ denote all subset-sum differences, including zero and both signs. A larger tuple is dependent exactly when it admits a nontrivial relation with coefficients $0,1,-1$. Thus $D$ plus $j$ outsiders fails to be dissociated exactly when a signed sum of the outsiders with at least one nonzero coefficient belongs to $\Delta(D)$. We can independently flip signs on any of the labels without affecting this test.

[The first program](prefix.py) computes the following small tables.

- There are 1,328 dissociated fives in $C$. The largest absolute difference on any of them is 86. Their common positive differences form $V=[27]\cup\{29\}$.
- There are 2,871 dissociated fours in $C$. Their largest absolute difference is 73.
- Every 25-subset of $V$ containing $C$ has a dissociated six. There are only 56 such subsets.

### An offset test

Suppose 21 outsiders can be oriented as $t+a$ for distinct offsets in $\{0\}\cup V$, with the minimum offset zero, all pairwise distances in $V$, and the following property. For any three and any dissociated four in $C$, no signed sum of those three with coefficient sum $1$ or $-1$ belongs to the four's differences. Zeros among the coefficients are allowed.

For a triple of offsets $a,b,c$, consider every four for which **none** of $b-a,c-a,c-b$ belongs to its differences. The only relation still available for that four requires $3t+a+b+c$ to belong to its differences. This forces $3t$ to be an integer in $[-73-3\cdot29,73]$ as soon as one such four occurs.

The `offset_bound` routine tries increasing offsets, keeping the pairwise distance test and intersecting the possible values of $3t$ whenever a triple imposes a constraint. Until a constraint occurs, all bits stay on, so an unconstrained nonintegral $3t$ is never lost. No branch reaches 21 offsets. This takes 33,654 nodes.

### Reduction to two bounded integer cases

**A noninteger occurs.** The integral part of $A$ is contained in $V$. Otherwise some dissociated five in $C$ extends by an integer outside $V$ and then by the noninteger. For the same reason the integral part has no dissociated six. Thus at least 21 points are nonintegral.

For every two nonintegral points $x,y$ and every dissociated five, one of $x-y,x+y$ must belong to the five's differences. Fixing one point shows that all the nonintegers are congruent up to sign modulo one. If their residue is not $1/2$, orient them to one residue. Only differences can now work, and every distance lies in $V$. Subtract their minimum to obtain offsets. A signed sum with net coefficient $\pm1$ is nonintegral, so the offset test rules out this case.

All nonintegers are therefore half-integers. If their maximum exceeds 172, comparison with it forces all their distances from this maximum into $V$. All are then above 86, so every pairwise distance belongs to $V$ as well. Again the offset test applies. We may bound the half-integers by 172.

**All points are integers.** Suppose the maximum $x$ exceeds 172. Every point at most 86 must belong to $V$, since otherwise some five could be extended by that point and by $x$. Their total size is at most 24, since the largest six elements of $V$ sum to 154 and a dissociated six could be extended by $x$. The remaining 21 or more points all exceed 86. Only differences can work in the two-point test, so they lie within 29 of $x$ and their mutual distances belong to $V$. Any signed sum of three of them with net coefficient $\pm1$ has magnitude at least $x-2\cdot29>73$. The offset test again gives a contradiction.

### Smaller ceilings

Use a graph on the remaining candidates. For integral inputs use $21,\ldots,172$ and require at least 25 vertices. In the half-integral case use twice the nonintegers, odd numbers below 344, and require at least 21 vertices. In that case the seed is also doubled when testing relations.

Two vertices must pass the two-point test with every dissociated five. Fix the largest vertex $c$ and keep its smaller neighbors. Retain an edge between $i,j$ only if the triple $i,j,c$ also passes with every dissociated four. The required smaller vertices form a clique. A greedy partition into independent sets bounds the clique size at each search node. The script tests every possible maximum. The largest maxima surviving are 78 for integers and 65 for doubled half-integers. In the second case all doubled integers are at most $2\max V=58$.

### Exact finite check

[The second program](interval.py) enumerates all dissociated sevens in the two intervals. The branch adding a label $x$ is kept precisely when the old subset sums and their translate by $x$ are disjoint. Delete the mandatory seed from each seven to get a set of candidates at least one of which must be omitted. Keep only inclusion-minimal constraints.

| Ground set | Required | Sevens | Minimal constraints | Search nodes | Survivors |
|---|---|---:|---:|---:|---:|
| $[65]$ | $2[20]$ | 394,841 | 4,370 | 944 | 4 |
| $[78]$ | $[20]$ | 8,160,731 | 29,917 | 64,593 | 6 |

Branch on the first omitted vertex of an unmet constraint, retaining all earlier vertices of that constraint. A collection of disjoint residual constraints bounds the remaining number of omissions from below. Stop once all constraints have been met or fewer than 45 points remain. Every successful leaf is exactly a listed 45-set. No larger solution is lost by stopping, since a successful leaf includes every point still available. The four doubled solutions are precisely rows C–F. All six rows in the integral case contain $C$, and their least element is one, so they represent distinct scaling classes.

Run the full computation with `python3 -B interval.py` from this directory. Python 3.9 or newer with assertions enabled suffices. It can take several minutes and several hundred megabytes of memory. No external solver, file of precomputed candidates or network request is used. The calculation leaves open what happens for sets with no scaled copy of $[20]$.
