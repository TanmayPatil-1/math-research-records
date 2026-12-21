# Seventy-six 23-point sets and their largest extensions

> Reading copy from [Erdos963-cores.zip](Erdos963-cores.zip). Code links to the archive refer to files inside it. Run the reproduction commands in the extracted directory.

**Tanmay Patil · Macedon · December 2026**  
A computer-assisted result on [Erdős problem 963](https://www.erdosproblems.com/963). All the unbounded classifications below use integer computation. Their verification is separate from Lean.

A set is dissociated when all its subsets have distinct sums. Its dimension is the largest size of a dissociated subset. Write $[n]=\{1,\ldots,n\}$. A positive integer set is primitive if its gcd is one.

## Results

1. A positive real set of 23 elements has dimension at most five exactly when it is a positive multiple of one of [these 76 integer sets](cores.txt). Every one of them has dimension five. The largest entry in the list is 30.
2. Let $A$ be a positive real set with no dissociated seven. Suppose some 23 of its elements contain no dissociated six. Then $|A|\le45$. At equality $A$ is a positive multiple of one of these **six sets**.

| Largest integer $m$ | Remove these from $[m]$ |
|---:|---|
| 47 | 40, 45 |
| 51 | 38, 41, 44, 47, 49, 50 |
| 51 | 39, 43, 44, 46, 49, 50 |
| 51 | 41, 42, 43, 44, 47, 50 |
| 51 | 41, 42, 43, 47, 48, 50 |
| 53 | 41, 43, 44, 45, 46, 49, 50, 52 |

3. In the primitive integer problem, 23 or more even elements in $A$ imply $|A|\le44$. Consequently any counterexample of size 46 has at least 24 odd elements and **every** 23-subset of it contains a dissociated six.
4. Within $[68]$, the same six rows give all positive examples of size at least 45 without a dissociated seven. This bounded statement has no assumption on 23-subsets.

The [table through 91](Table.md) gives a continuous sequence of exact values and a [proposed b-file](b401005.txt). The [residue-class argument](Ranges.md) gives two further lower bounds, seven dissociated elements at size 122 and eight at size 306.

The extra hypothesis in part 2 is important. The unrestricted positive threshold for seven and the conjecture for all $n$ remain undecided by this work.

## Why the 23-point list is exhaustive

First read [the companion argument for 24 points](Rigidity.md). It proves that a positive real set without a dissociated six has size at most 24, and at size 24 must be a multiple of $X=[21]\cup\{24,25,27\}$. It also proves the required bounds for smaller dimensions. Its passage from real sets to primitive integer sets works unchanged for a finite list. Indeed the integral approximations preserve subset-sum equalities. As their scale grows, their ratios converge to the original ratios. One row must occur on an infinite subsequence.

For a primitive 23-set without six, there is an odd element. The evens cannot contain a dissociated five because it could be enlarged by an odd. There are at most 13 evens and at most 14 odds. The companion calculations cover all except one split.

| Odd count | Argument | Number obtained |
|---:|---|---:|
| 14 | Only eight even extensions are possible, but nine are needed. | 0 |
| 13 | The progression argument still applies because ten even values exceed the generic nine. | 20 |
| 12 | Reduce the allowed even values on the surviving spaces as below. | 38 |
| 11 | Test the 29 primitive possibilities for the 12 evens, up to scale. | 18 |
| 10 | Use the unique primitive possibility for the 13 evens, up to scale. | 0 |

For 12 odds, the [row search](Erdos963-cores.zip) and the [cone search](Erdos963-cores.zip) use the same necessary collision principle as for 13 odds. The two calculations separately exhaust 7,656 initial patterns. Each surviving space has dimension at most three after the parity and order tests. The labels are integer vectors giving the odd entries up to sign. We can drop the order inequalities after this step. Extra candidates are discarded by checking every proposed final set directly.

### Dimension reduction for twelve odd labels

The [reducer](Erdos963-cores.zip) uses the following argument. For a dissociated five of the odd elements, each even element must be a signed sum of two or four of the five. Otherwise it would extend that five. Common terms in equal subset sums can always be cancelled. Write $D(T)$ for the nonempty even-support sums on a five $T$, identifying a vector with its negative. We need at least eleven distinct common magnitudes.

Compute $D(T)$ on the vector labels. Ignore a five with a formal even-support relation, which persists on specialization. An odd-support relation is impossible on odd values. Intersect the remaining lists and stop early if fewer than eleven columns remain. Each time a list reduces the intersection, record the following exceptional equations.

- A nonzero member of the new list may specialize to zero. This covers the possibility that the five becomes dependent. Include these equations for the initial list as well.
- If column $v$ is removed, it could still be available numerically. It must agree up to sign with some $w$ in that list. Record $v\pm w=0$. The removal guarantees a nonzero equation.

An actual solution either satisfies a recorded equation or uses eleven surviving columns. In the latter case, for each possible selection of eleven, the program exhibits a formally dissociated six among the 23 labels. A signed relation on this six must become true. Each such equation is again nonzero. This covers all possibilities, including coincident columns at a special parameter value. When a list does not reduce the intersection, ignoring it merely relaxes the test.

Each nonzero equation lowers the dimension. In three variables project onto its plane and repeat. In two variables the equation fixes a rational direction. If $r<11$ columns survive and no five used in the intersection degenerates, at least $11-r$ distinct removed columns have to be restored along that **same** direction. Counting at most one incidence per removed column and direction therefore gives a safe pruning test. A length-one direction yields a list of absolute values. Divide by the gcd and check positivity, distinctness and oddness.

Two implementation details make the reduction reproducible.

- Determinants express vector labels in a basis of independent rows, up to one common nonzero multiplier. Invertible coordinate changes, permutations and individual sign reversals preserve the specialization problem. The two-dimensional line projections use a perpendicular vector. In dimension three we eliminate one nonzero coefficient by cross multiplication.
- For speed, the program represents vector entries by a single signed integer in radix $64M+1$, where $M$ is the largest absolute coordinate at that step. A difference of two signed sums on odd fives uses at most eight terms. A relation on six extended labels uses at most six columns of at most four terms each. Thus the absolute value of each tested coordinate is at most $24M$, less than half the radix. Balanced digits recover the original vector exactly, with no carries.

Finally the scalar five-element lists are intersected directly. There is a dissociated five among 12 odd elements by the odd bound for dimension four. Dividing the odds by their gcd thus forces the same division of every even element. In a primitive solution this odd gcd is one. Test all eleven-element even selections and the full 23-element sets. Both terminal calculations must give exactly the same 38 sets in this split. A third search on $[30]$ returns all 76 rows when all 23-subsets of its larger terminal sets are included.

## Why the largest extensions are exactly the six rows

Scale the chosen 23 elements to their primitive row $B$ in the list. For each dissociated five or four $T$ in $B$ let $\Delta(T)$ contain all subset-sum differences, including both signs and zero. Write $D$ and $H$ for the largest absolute differences for fives and fours respectively, and $V$ for the intersection of the positive differences for fives. Assume $|A|\ge45$.

**Many evens in a primitive set.** A primitive integer example at 45 or more with at least 23 evens would have 23 or 24 evens, because an odd element extends any dissociated six of evens. After dividing the evens by their gcd one gets one of the 76 rows or $X$. Use [the pair test from the companion note](Rigidity.md) with five evens in place of four. If the common odd residue up to sign is not its own negative, or if the largest odd exceeds twice the largest five-difference times the even gcd, only distances between oriented odds can work. For three chosen offsets and any dissociated four, one of the three distances must also work. In the large case, a sum of two odds exceeds the four-element total. In the residue case it has the wrong residue. A dependence must use two odds by parity. The [search](Erdos963-cores.zip) enforces these conditions and rules out the offset case. Otherwise primitivity forces the even gcd to be two. Test the bounded odd choices by the same pair and triple conditions, now allowing both pair sums and differences. Check all surviving selections directly for a dissociated seven. None survive. The tests need just 22 odds with 23 evens, or 21 odds with 24 evens.

**Offsets in a real set.** The following finite test applies to any 21 oriented elements of the form $t+a$, with distinct offsets in $\{0\}\cup V$, including zero, and all distances in $V$. Suppose every signed sum on up to three of them with net coefficient $1$ or $-1$ is outside the relevant four-differences. For a triple $a,b,c$ and any dissociated four missing all three distances, only $3t+a+b+c$ can supply a dependence, up to sign. The first such constraint forces $3t$ to be an integer between $-H-3\max V$ and $H$. Intersect the possible integers on every further constraint. If there are no constraints the test retains every possibility. The [offset calculation](Erdos963-cores.zip) finds no feasible 21 offsets for any of the 76 choices of $B$.

**Nonintegral extensions.** If there is a noninteger, the integer part cannot contain a dissociated six, so it has at most 24 elements. Each pair of nonintegers must have sum or difference in $\Delta(T)$ for every dissociated five $T$ in $B$. Thus all nonintegers coincide modulo one up to changing signs. For a residue other than one half, orient them alike. Only differences can work and signed sums of net coefficient $\pm1$ are nonintegral. This gives 21 forbidden offsets. For residue one half, doubling the set gives a primitive integer example with at least 23 evens, which was just excluded.

**Large integral extensions.** If the maximum is $x>2D$, any element at most $D$ belongs to $V$. Otherwise extend a dissociated five by this element and then by $x$. The sum of the six largest members of $V$ is at most $2D$, checked separately for each $B$. Hence there are at most 24 elements at most $D$, since $x$ could extend any dissociated six among them. For the at least 21 remaining elements, only distances can work with the fives. These elements lie in $[x-\max V,x]$. The test verifies $2D-2\max V\ge H$, so signed sums of net coefficient $\pm1$ on up to three have magnitude greater than $H$. This again gives forbidden offsets.

**The remaining integer interval.** For each candidate maximum $c$ between 69 and $2D$, retain outsiders that can join $c$ without extending any dissociated five of $B$ to seven. Join two retained outsiders if they pass the corresponding pair test and if, together with $c$, they extend no dissociated four of $B$ to seven. Any completion requires a clique of size 21. Exhaustion with a greedy coloring bound excludes these cliques. Thus the maximum is at most 68.

The [interval program](Erdos963-cores.zip) enumerates all 925,119 dissociated sevens in $[68]$. To omit at most 23 vertices and meet every seven, branch on the first omitted vertex in a surviving row. A disjoint family of rows forces at least as many omissions. The sum of the largest remaining vertex frequencies bounds how many rows the available omissions can cover. Every terminal retains at most 45 elements. The six 45-point sets listed above are independently tested for the absence of a dissociated seven. All contain $[23]$, itself one of the 76 rows.

## Reproduction and attribution

Use Python 3.9 or newer without optimization and a C++17 compiler. Run `python3 -B verify.py`, `python3 -B verify23.py` and `python3 -B totals.py` to decode and recombine the included logs. Checking recorded terminals alone does not certify that an enumerator ran to completion. Run `sh reproduce.sh` to regenerate them in a fresh directory. Full reproduction can take hours.

The classification strengthens the [earlier initial-segment result](https://github.com/TanmayPatil-1/math-research-records/blob/ee1c5f4be7cceb8da1b783d1abd5c0b37176d538/records/erdos-963-seven/Extensions.md). Prior constructions by Fabian Arevalo and BAKKAOUI and related earlier threshold proposals by NoelSilva are credited in [the companion note](Rigidity.md). No claim of priority is made.

Tanmay Patil directed this work. OpenAI Codex produced the proofs, programs and text. Code is under MIT and text under CC BY 4.0.
