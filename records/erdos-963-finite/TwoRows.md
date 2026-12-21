# A two-row exclusion for Erdős 963

> Reading copy from [Erdos963-tworows.zip](Erdos963-tworows.zip). Code links to the archive refer to files inside it. Run the reproduction commands in the extracted directory.

**Tanmay Patil · Macedon · December 2026**

This note addresses [review question 2](https://github.com/sivouyair/erdos-963-dissociation/issues/1) concerning the last branch of [NoelSilva's Note U, p. 9, Corrección AC](https://github.com/sivouyair/erdos-963-dissociation/blob/2bef538b28e3f1337212e6b22893e537cdefd89c/audit/AE/U/Nota_U.typ). The argument fixes a single opposite point and keeps both rows on the same side of a parity split. It also covers a larger side of size ten.

## Statement

Call a finite set of real numbers *free* if two subsets of equal size and equal sum must be identical. Write $S(E)$ for its sum and $D_j(E)$ for all sums $\sum_{x\in E}c_x x$ with $c_x\in\{-1,0,1\}$ and $\sum c_x=j$.

**Lemma.** Suppose $A$ has at least 19 distinct real numbers and no free seven. For every pair of real numbers $z,w$ there is a free six $E\subseteq A$ such that

$$
z\notin D_4(E) \qquad\text{and}\qquad w\ne S(E).
$$

**Application.** Use U's assumptions and notation on pp. 6 and 9. In the branch $x=a$, $b>y$, choose $p$ from the other residue $13\alpha$ modulo 32. No free six of $A$ has $-p\in D_3(E)$, since $-13\alpha$ and $3\alpha$ differ modulo 32. For $c\ge 2$, U's opposite-point condition excludes a free seven in $A$, since every point of $C$ would have to equal the negative of its total. Fix **one** $q\in C$. The three alternatives on p. 6 reduce to

$$
p-q\in D_4(E)\qquad\text{or}\qquad p+q=S(E)
$$

for every free six. The lemma with $z=p-q$ and $w=p+q$ contradicts $a\ge 19$. This covers the requested $c\ge 10$ under these branch hypotheses. We use the stated residue restrictions of U. We do not verify its entire enumeration or the other parts of the manuscript.

## Proof

Keep any 19 points. It suffices to exclude an integer counterexample. Indeed, if every free six were covered by one of the two equalities, express the points and $z,w$ in a basis of their finite-dimensional rational span. Send the basis elements to sufficiently close rationals so that the 19 images stay distinct. All original rational linear equalities survive. In particular, no free seven can appear and any free six in the image was free before the map, so its covering equality survives too. Clear denominators together.

Let $g>0$ be the gcd of differences. The two residue classes modulo $2g$ are both occupied. Label the larger one $U$ in residue $r$ and the smaller one $V$ in residue $r+g$, with sizes $u\ge v$. A free selection from one side stays free upon adding one point from the other. In a balanced relation, subtract $r$ from every point and reduce modulo $2g$ to see that the exceptional point must have coefficient zero. For the other orientation subtract $r+g$. Thus neither side contains a free six.

For a free five $Q$ put

$$
B_Q=\{S(Q)-i:i\in Q\},\qquad C_Q=\{S(Q)-i-j:i,j\in Q\}.
$$

Repetition $i=j$ is allowed. The sets are $D_4(Q)$ and $D_3(Q)$, respectively. The following are the only computational inputs.

| Size of a set with no free six | Conclusion |
|---:|---|
| 10 | Some free fives $Q,R$ have disjoint $B$ lists and at most four common $C$ values. |
| 11 | Some free fives $Q,R$ have disjoint $B$ lists and at most one common $C$ value. |
| 14 | No such set exists. |

Consequently $10\le u\le13$. Use the first row when $u=10$ and apply the second to any eleven points of $U$ otherwise. For each $t\in V$, both $Q\cup\{t\}$ and $R\cup\{t\}$ are free. If the asserted conclusion fails for all free sixes, splitting according to the coefficient of $t$ gives

$$
z\in B_Q,\quad z-t\in C_Q,\quad t=S(Q)-z,\quad\text{or}\quad t=w-S(Q)
$$

and similarly for $R$. The last two alternatives for either row account for at most four values of $t$. Outside these four, one cannot use the first alternative in both rows because the $B$ lists are disjoint. The first in one row and second in the other cannot mix either. The corresponding values of $z$ are $4r$ and $4r+g$ modulo $2g$. Hence $z-t\in C_Q\cap C_R$. It follows that

$$
v\le 4+|C_Q\cap C_R|.
$$

At $u=10$ this says $9\le8$. At $u\ge11$ it says $6\le v\le5$. This proves the lemma.

## Why the computation covers unbounded sets

[TwoRows.cc](TwoRows.cc) uses exact linear equations on five retained points. There is no bound on their gaps. The input size is 10, 11 or 14.

1. Scan in increasing order, retaining a point whenever freedom is preserved. With at most four retained points, any rejection is the sum of the larger two of a triple minus the smallest. This allows at most $4+\binom43=8$ points in all. Thus the scan of a set with no free six retains exactly five points $x_0<\cdots<x_4$.
2. Cancel common entries in a collision causing a rejection. The new point exceeds every point involved. Pair collisions give ten slots $x_j+x_k-x_i$ for $i<j<k$. A triple collision uses all five retained points and gives one of the following four slots.

$$
\begin{aligned}
&x_4+x_2+x_3-x_0-x_1,\qquad x_4+x_1+x_3-x_0-x_2,\\
&x_1+x_2+x_3-x_4-x_0,\qquad x_4\pm(x_0+x_3-x_1-x_2).
\end{aligned}
$$

If $x_4$ is subtracted, the other subtracted point must be $x_0$ for the result to exceed $x_4$. Otherwise take the positive difference of the sums of two disjoint pairs on the first four points. At most one sign works in the final slot. Select $n-5$ slots from 14 and allow the extra sign only when that slot occurs. Distinct rejected points always use distinct slots.

3. For each pattern the labels are linear forms on the $x_i$. A six containing all five retained points already has a collision. For every other six, check the 45 disjoint-pair equalities and ten complementary-triple equalities. If no equality holds identically, every admissible specialization is on at least one of their kernels. Restrict to each, then repeat. Equality of reduced equation matrices is used only within the same pattern.
4. Discard coincident labels and a collision on the retained five. In a primitive nonzero equation of coefficient sum zero, the suffix sums are the coefficients of the positive consecutive gaps. They must have both signs. An equation with every coefficient of magnitude at most one would violate freedom of the retained five. At rank three, only translation and one scale remain, so the order and every equality are decided. Rank four would identify all five points.
5. Once all sixes have identical collisions, a surviving 14-point family would stop the program with an error. For smaller inputs, find two fives satisfying the table when entries are compared as vectors on the current kernel. A specialization can spoil this witness only by a pair-sum collision in one of the fives, a new equality between their two $B$ lists, or a new equality between their two $C$ lists. In particular, collapsing two entries of a single list cannot by itself increase the intersection. Restrict to every such new equation and repeat the witness test there. Rank increases on each restriction. Failing to find a witness stops the program with an error.

## Reproduction and scope

Run the following from the extracted directory with Clang, Lean and Lake available.

~~~sh
sh check.sh
sh replay.sh
~~~

The C++ check has assertions enabled and stops on undefined arithmetic detected by the sanitizer. The [recorded output](pairs.log) includes the counts by rank. There are 2,717 patterns at size 10, 4,290 at size 11 and 3,289 at size 14. [TwoRows.lean](TwoRows.lean) verifies the residue separation, the bound on $v$ and the final contradiction given the two rows and the expanded alternatives. Its [kernel replay](tworows.log) reports only the standard axioms. The search, its coverage argument, the reduction to integers and the application to U are outside that formalization.

The direct, difference and total alternatives and the review question are due to NoelSilva. Tanmay Patil directed this work. OpenAI Codex produced the argument, software and notes. Code is licensed under MIT and text under CC BY 4.0.
