# Rigidity at 24 positive numbers and 49 real numbers

> Reading copy from [Erdos963-cores.zip](Erdos963-cores.zip). Code links to the archive refer to files inside it. Run the reproduction commands in the extracted directory.

**Tanmay Patil · Macedon · December 2026**  
Computer-assisted proof for review. The programs in this folder use integer arithmetic. The unbounded searches have not been formalized in Lean.

A set is *dissociated* if different subsets have different sums, including the empty sum. Its dimension is the largest size of a dissociated subset. Equivalently, a dissociated set admits no nonzero relation with coefficients in $\{-1,0,1\}$, by cancelling common terms. Individual sign choices and scaling by a common nonzero factor preserve the absence of such relations.

Write $[n]=\{1,\ldots,n\}$ and define

$$
Y=[10]\cup\{12,13,15\},\qquad X=[21]\cup\{24,25,27\}.
$$

**Main result.** A positive real set of size 24 with no dissociated six is $uX$ for some $u>0$. Such a set has dimension five. The analogous positive result at size 13 without a dissociated five gives precisely the dilates of $Y$.

This strengthens the numerical thresholds by classifying equality. [Fabian Arevalo](https://fabianarevalo.com/dissociated-subsets) gave $X$ and credits BAKKAOUI for $Y$. [NoelSilva's note J](https://github.com/sivouyair/erdos-963-dissociation/blob/main/notes/J.pdf) and [edition AE, part T](https://github.com/sivouyair/erdos-963-dissociation/blob/main/audit/AE/Erdos963_AE.pdf) already proposed the cutoff at 25. The [Lean fifth-threshold proof](https://github.com/farev/Matematica/pull/2) establishes the cutoff at 14. This note makes no priority claim.

## Consequences for Erdős 963

Two different deletions of interior points from a 25-element positive obstruction would give two 24-element obstructions with the same minimum. They would have the same scale and hence be identical, a contradiction. Thus $m_6=25$.

In a real set, zero does not contribute and only one sign of any magnitude can be used in a dissociated subset. Its dimension equals that of its set of positive magnitudes. Hence the only real 49-point obstructions without six are

$$
\{0\}\cup uX\cup(-uX).
$$

The 48-point obstructions are precisely their one-point deletions. At 50 real numbers, six are always forced. Conversely [the Lean example at 91](https://github.com/TanmayPatil-1/math-research-records/blob/ee1c5f4be7cceb8da1b783d1abd5c0b37176d538/records/erdos-963-seven/Symmetric.lean) prevents seven throughout that range. Taken together, these arguments give $f(n)=6$ for $50\le n\le91$. This combines a computational upper bound on obstruction size with a kernel-checked construction.

An additional consequence is available from the [classification for an initial segment](https://github.com/TanmayPatil-1/math-research-records/blob/ee1c5f4be7cceb8da1b783d1abd5c0b37176d538/records/erdos-963-seven/Extensions.md). If a positive real set with no seven contains any 24-point subset with no six, it has at most 45 points. At 45 it is a dilate of one of the six rows there. In the primitive integer problem, the even part of a set with no seven has no six. If that even part has 24 elements then the full set has at most 44. Indeed the even part is $uX$ with $u$ even, and all six 45-point extensions of $uX$ consist of multiples of $u$, which precludes an odd element.

**Conditional comparison.** If one assumes the separate bound $F(6)\le31$ for odd sets proposed in part T of AE, the last paragraph improves the bound $G(6)\le55$ to $G(6)\le54$. Either the even part has at most 23 elements or the full size is at most 44. The present computations do not verify that external bound.

## Passing to integers without losing rigidity

For a given positive real input, let $S$ be its finite set of subset sums. Choose an arbitrarily large $L$ that makes distinct sums more than one apart after multiplication by $L$. For sufficiently many positive integers $j$, sort the vectors of fractional parts of $jLs$, $s\in S$, according to which third of the unit interval each coordinate occupies. Two indices $j>i$ land in the same box. Then

$$P(s)=\lfloor jLs\rfloor-\lfloor iLs\rfloor$$

differs from $(j-i)Ls$ by less than $1/3$. This strictly increasing integer map fixes zero. For $a+b=c$ in $S$ the integer $P(a)+P(b)-P(c)$ has magnitude below one and is zero. Inductively every equality of subset sums is preserved. Hence any obstruction gives an integer obstruction. If the latter always has the same primitive shape then take $L\to\infty$. Ratios of ordered images to their least element converge to the original ratios, so the original shape is the same. For integers, divide by the common gcd.

## Two unbounded classifications

Write a primitive 24-set as its evens $E$ and odds $O$. At least one odd exists. A dissociated five among the evens could be extended by any odd. Two exact searches give the following input tables. Counts are distinct after gcd normalization.

| Input | Size | Primitive possibilities |
|---|---:|---|
| Positive without five | 14 | none |
| Positive without five | 13 | only $Y$ |
| Positive without five | 12 | 29 |
| Odd without six | 15 | none |
| Odd without six | 14 | the odd numbers through 29 other than 25 |
| Odd without six | 13 | signed arithmetic progressions and [148 more sets](exceptions.txt) |

Here a signed progression consists of 13 distinct magnitudes $|x+jh|$, $-6\le j\le6$. This representation is possible exactly when signs may be chosen to give an arithmetic progression. Every such progression avoids six. A direct check of all six-index subsets gives a balanced relation, which persists at every specialization.

### Why only finitely many patterns are needed

Inspect the input from largest to smallest, retaining a term precisely when dissociation is preserved. A rejected term is the magnitude of a signed sum of larger retained generators. With at most three retained generators a positive set has at most seven terms. With at most four retained generators an odd set has at most eight. Thus the positive and odd searches respectively have four and five retained terms. All nontrivial supports are enumerated, odd supports only for the odd problem.

Orient the greatest term in the support positively. For the least term $v$, both $|t+v|$ and $|t-v|$ cannot be smaller than $v$. Group these sign options in a slot and use at most one per slot. A linear form in strictly increasing positive variables is positive somewhere exactly when at least one of its suffix sums is positive, by taking successive differences of the variables. This gives a safe prefilter for each of $v\pm(t\pm v)>0$. The four-generator problem leaves 13 slots. The numbers of patterns for 12, 13 and 14 terms are 2,079, 1,210 and 506.

For five odd generators $a<b<c<d<e$ the ten triples give ten slots, namely $|w-u-v|$ for $u<v<w$. The five-term support gives four more. The possible $t$ before adjoining $\pm a$ are

$$e-b-c-d,\quad e-b-c+d,\quad e-b+c-d,\quad e+b-c-d.$$

The middle two are positive, so the coefficient of $a$ must be negative in those cases. Each of the other two admits both options before the order constraints. The resulting pattern counts for 13, 14 and 15 terms are 7,359, 5,368 and 2,926. A representation need not be unique. Any choice of one representation per rejection works because two distinct rejected values cannot share a slot.

### Enforcing every required collision

Each label, up to sign, is a linear form on the ordered generators. At any stage reject a forced zero, forced coincidence up to sign or forced dependence among the retained generators. If a tuple of one more than the allowed dimension is independent as forms on the current space, the actual input must lie on a new hyperplane. Enumerate every signed relation on the tuple, up to overall reversal. Support sizes one and two are impossible. On odd labels only even support sizes occur. The dimension drops strictly. A state with no such tuple is a terminal space.

[The row search](Erdos963-cores.zip) uses fraction-free elimination. A primitive equality row must have suffix sums of both signs and must have some coefficient of magnitude greater than one. For odd generators its coefficient sum is even. All these tests are necessary also for any integer combination of equations after making it primitive. Repeated equation spaces for a fixed pattern are memoized. At a one-dimensional state use the primitive generator vector and check the order and slot inequalities directly. [The terminal decoder](Erdos963-cores.zip) handles remaining order inequalities by exact elimination. If an integer row annihilating the space has odd coefficient sum the space has no all-odd point. [The four-generator row search](Erdos963-cores.zip) uses the corresponding tests without parity.

[The odd cone program](Erdos963-cores.zip) and [positive cone program](Erdos963-cores.zip) instead keep the extreme rays of the closure of the region given by the strict inequalities. A new nontrivial equality must take both signs on these rays to cut the relative interior. Form the section by retaining zero rays and intersecting crossing two-dimensional faces with the hyperplane. Two rays span such a face precisely when no other ray lies on all their common active inequalities. Indeed those inequalities define the least face containing both, and a pointed polyhedral cone is generated by its extreme rays. The same clipping operation with the positive rays retained introduces each initial inequality. [The parity check](Erdos963-cores.zip) only discards a span when it can exhibit a vanishing integer row with odd coefficient sum.

For the 13-odd search every surviving space of dimension above one is checked to be a signed progression **as vector labels**, before specialization. The test requires equality of all 13 forms up to individual signs, with no repetitions. Remove the progressions from the one-dimensional list as well. The 148 remaining sets have maximum at most 45. A third, direct enumeration of all 13-subsets of the odds through 45 finds 172 solutions, exactly 148 of which are outside the progression family.

## Combining the two parts

Let $\Delta(D)$ be the positive differences of two subset sums of $D$, equivalently its positive ternary sums.

**At least 13 odds.** Divide the odds by their odd gcd $g$. Every even element divided by $g$ must lie in $\Delta(D)$ for every dissociated five of the reduced odds, since it cannot extend that five. This forces an even integer quotient, and primitivity then gives $g=1$. At size 14 the common even list is just $2,4,\ldots,16$, too short for the ten evens required.

For the progressions at size 13 take $x,h>0$ by reflections, with $x$ odd, $h$ even and $\gcd(x,h)=1$. The following four index sets are formally dissociated over the two variables.

~~~text
-6 -5 -4 -2  1
-1  2  4  5  6
-6 -5 -1  3  6
-6 -3  0  4  5
~~~

An even extension is a signed sum of two or four terms. Up to sign the formal common list on these four fives consists only of $h,2h,\ldots,8h,2x+h$. We would need eleven values. So either a five degenerates, or two distinct forms become equal up to sign. In both events a nonzero $p x+q h=0$ occurs with $|p|\le8$ and $|q|\le44$, since the four largest absolute indices sum to 22. Both coefficients are then nonzero. Hence $h\le8$ and $x\le44$. [The progression check](Erdos963-cores.zip) gives 74 candidates. For these and the 148 exceptions, intersect the even extension lists and test every 11-subset. Only $X$ survives.

**At most 12 odds.** Then $|E|$ is 12 or 13. Write $E=gB$ where $g$ is its even gcd. For a dissociated four $D$ in $B$, any two distinct odds $x,y$ force either $|x-y|/g$ or $(x+y)/g$ into $\Delta(D)$, since a dependence must use both odds. Let $V$ be the intersection of the difference sets over all such fours and $M$ their largest entry.

All odds coincide up to sign modulo $g$. If twice their common residue is nonzero modulo $g$, orient them alike. Only differences work, so after subtracting the least oriented value and dividing by $g$ the offsets start at zero and all distances belong to $V$. The same conclusion holds with the original signs if the largest odd exceeds $2Mg$. Comparison with it forces every other odd above $Mg$. For each offset clique we find three offsets and a dissociated triple of $B$ whose differences avoid all three distances. This contradicts dependence of those six labels. Exactly two odds would have to be used and only their difference is available. In the large case the sum exceeds the total of the triple, which the program bounds by $2M$.

Otherwise $2x/g$ is integral for every odd. Primitivity gives $g=2$, and the odds are at most $4M$. Enumerate every clique passing the pair test, then test the full set directly for six. [The combination program](Erdos963-cores.zip) examines 840 bounded cliques and 6 offset cliques for 13 evens, and 12,451 bounded and 15 offset cliques for 12 evens. All are ruled out.

## Reproduction and scope

Use Python 3.9 or later with assertions enabled. Run **python3 -B verify.py** to decode recorded terminals, check both classifications and recombine the two parity classes. This checks the logs, not their exhaustiveness. To regenerate them run **sh reproduce.sh** with Clang available. It uses a fresh temporary directory, one worker at a time and undefined-behavior checks. A full run can take hours. Counts include equivalent search patterns. CPU times vary.

The two enumerators share the descending greedy reduction and the principle of forcing a signed collision. They differ in how they enumerate the slots, represent subspaces and cut the search. No external theorem on the odd bound in dimension six is needed for the classifications or the exact range for $f$. The conditional comparison above is the only statement here using that unverified input.

Tanmay Patil directed this work. OpenAI Codex produced the proofs, programs and text. This is a research draft, with code under MIT and text under CC BY 4.0.
