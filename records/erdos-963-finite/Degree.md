# Common degree-three values and the eight groups of seventeen

> Reading copy from [Erdos963-degree.zip](Erdos963-degree.zip). Code links to the archive refer to files inside it. Run the reproduction commands in the extracted directory.

**Tanmay Patil · Macedon · December 2026**

This note addresses a part of [review question 3](https://github.com/sivouyair/erdos-963-dissociation/issues/1) about [NoelSilva’s Note V, edition AE](https://github.com/sivouyair/erdos-963-dissociation/blob/2bef538b28e3f1337212e6b22893e537cdefd89c/audit/AE/V/Nota_V.typ). It gives smaller upper bounds in the degree-three row on p. 6 and an alternative exclusion of the uniform distribution on p. 13. It does not establish that the other distributions have all been eliminated, or verify the full argument for 512 real numbers.

Call a set **free** if distinct subsets of the same size have distinct sums. Write $D_j(T)$ for the sums $\sum_{x\in T} c_x x$ with $c_x\in\{-1,0,1\}$ and $\sum c_x=j$. Write $S(T)$ for the total. The number bounded here is

$$
K(X)=\left|\bigcap_{T\subseteq X,\ |T|=6,\ T\text{ free}}D_3(T)\right|.
$$

**Result.** For a finite set $X$ of distinct integers with no free seven we obtain the last row below. These are upper bounds, with no assertion of sharpness.

| Size | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Note V, p. 6 | 33 | 20 | 13 | 9 | 8 | 2 | 0 |
| This argument | 18 | 14 | 10 | 5 | 4 | 2 | 0 |

At size 17 the upper bound is already below the size of a neighboring group. This is the key to the application below.

## The two lists to count

Let $g$ be the largest power of two dividing all differences of $X$. Modulo $2g$ the two classes $F,W$ are nonempty, with residues $r,r+g$ and sizes $f\ge w$. A free set in one class extends by any one point of the other. Subtract its own residue and reduce a degree-zero relation modulo $2g$ to force the coefficient of the added point to be zero. Neither class therefore contains a free six. Each has at most 13 points by the 14-point check in the [companion computation](https://github.com/TanmayPatil-1/math-research-records/blob/main/records/erdos-963-finite/TwoRows.md).

For a free five $Q$ in $F$ put $A_Q=D_2(Q)$, $B_Q=D_4(Q)$, $C_Q=D_3(Q)$. Define

$$
I(F)=\bigcap_Q C_Q,\qquad
J(F)=\bigcap_{Q,R:\ B_Q\cap B_R=\varnothing}(A_Q\cup A_R).
$$

For $f\ge 9$ the search always exhibits a pair in the second intersection. Each $t\in W$ gives a free six satisfying

$$
D_3(Q\cup\{t\})=C_Q\cup(t+A_Q)\cup(-t+B_Q).
$$

The first part is in residue $3r$ modulo $2g$ and the other two in $3r+g$. In the first residue, a common value must belong to $I(F)$. In the second, for every pair used in $J(F)$ it is impossible to use both $B$ lists, since this would put the same value $n+t$ in disjoint sets. Consequently $n-t\in J(F)$ for every $t$.

If $P$ is the nonempty set of common values in that second residue then $P-W\subseteq J(F)$. The ordered difference bound $|P-W|\ge |P|+w-1$ follows by taking the smallest element of $P$ minus the elements of $W$ in decreasing order, then keeping the smallest element of $W$ and increasing the element of $P$. Thus

$$
K(X)\le |I(F)|+\max(0,|J(F)|+1-w).
$$

When $w\ge8$, using both orientations gives the additional bound $K(X)\le |I(F)|+|I(W)|$. In particular $f=w=8$ needs no $J$ estimate. The same bounds hold when testing only the indicated sixes consisting of a free five on one side and one point on the other, in both orientations when needed.

## Finite inputs

The bounds from [Lists.cc](Lists.cc) are for arbitrary distinct integers with no free six, without a diameter restriction.

| Size | Upper bound on $\lvert I\rvert$ | Upper bound on $\lvert J\rvert$ | Patterns |
|---:|---:|---:|---:|
| 8 | 9 | unused | 9,880 |
| 9 | 5 | 19 | 1,287 |
| 10 | 4 | 13 | 2,717 |
| 11 | 0 | 11 | 4,290 |
| 12 | 0 | 7 | 5,148 |
| 13 | 0 | 3 | 4,719 |

At size ten the **joint** bound is $|I|+|J|\le13$. At sizes twelve and thirteen the following intersection is also empty.

$$
\bigcap_{Q,R:\ B_Q\cap B_R=\varnothing}(C_Q\cup C_R)=\varnothing. \tag{1}
$$

Substitute the table in the two inequalities for $K(X)$ and maximize over $f+w=|X|$ with $w\le f\le13$. For example, at 17 the splits $9+8$, $10+7$, $11+6$, $12+5$ and $13+4$ give at most $14,7,6,3,0$, respectively. The last case has $3+1-4=0$ and no contribution from $I$.

## Excluding the uniform split

**Claim.** Take positive odd integers and change signs individually to make them 1 modulo four. If all eight resulting classes modulo 32 have at least 17 points, the original set contains nine elements with all subset sums different.

Sign changes preserve the absence of nonzero relations with coefficients in $\{-1,0,1\}$, which characterizes distinct subset sums. Keep 17 per class and assume for a contradiction that every nine admit a nonzero relation. Order the classes by successive powers of $-3$ modulo 32, starting anywhere. Call the groups in positions $0,1,4,6$ respectively $X,Y,V,H$. Dividing the residues by the first residue gives $1,-3,17,25$.

No group $X$ contains a free seven. If it did, add one point of $V$ and one of $H$. Modulo 32 the only possible nontrivial relation, up to sign, uses the seven with coefficient one, the point of $H$ with coefficient one and the point of $V$ with coefficient zero. Every point of $H$ would be the negative of the same total.

Take a free six $T$ in $X$, one $u\in V$, one $p\in Y$ and one $q\in H$. With coefficients $a,b,c$ on $u,p,q$ and degree $d$ on $T$, we need

$$
d+17a-3b+25c\equiv0\pmod{32},\qquad |d|\le6.
$$

If $b=c=0$, then $a=d=0$ and freedom excludes the relation. Otherwise orient the first nonzero of $b,c$ positively. The possibilities are $(a,b,c,d)=(0,1,0,3),(0,1,-1,-4),(-1,1,1,-5)$. They give $-p\in D_3(T)$, $p-q\in D_4(T)$ or $p+q-u\in D_5(T)$. The last covers at most six choices of $u$. Varying $u$ for every $q$ proves

$$
-p\in D_3(T)\qquad\text{or}\qquad p-H\subseteq D_4(T). \tag{2}
$$

**First consequence.** Some $p$ fails the first alternative on a six of the indicated five-plus-one form, since $17>14$. For that six,

$$
D_4(Q\cup\{t\})=B_Q\cup(t+C_Q)\cup\{S(Q)-t\}.
$$

The two residues relative to the split have capacities at most 5 and 16. This applies in either orientation of the split. The 17 distinct values of $p-H$ must therefore occupy both residues. All differences of $H$ are divisible by $g$ and at least one fails divisibility by $2g$. Its own split has the same power of two as that of $X$ and smaller part at most five. Since the choice of the first group was arbitrary, **every** group has split $12+5$ or $13+4$.

**Second consequence.** Fix any $p\in Y$ and now use the larger side $F$ of $X$ for the free fives. Suppose $-p$ is outside the residue $3r+g$ modulo $2g$. A direct representation on $Q\cup\{t\}$ then requires $-p\in C_Q$. If every $Q$ has this property, (1) already fails. Otherwise (2) for a missing row implies that there is some $q\in H$ with $p-q$ in residue $4r$, because at most 16 values can be in the other residue. Fix this same $q$ for the rest of the proof. For every row $Q$,

$$
-p\in C_Q\qquad\text{or}\qquad p-q\in B_Q.
$$

For disjoint $B_Q,B_R$ this gives $-p\in C_Q\cup C_R$, again contradicting (1). Thus all of $Y$ lies in one residue modulo $2g$. The power of two dividing all its differences strictly exceeds the one for $X$. Going around all eight groups would give a strict increase back to the starting value, a contradiction.

## Why the enumeration covers specializations

For sizes nine to thirteen, start with the five retained variables from the increasing greedy construction in the [two-row note](https://github.com/TanmayPatil-1/math-research-records/blob/main/records/erdos-963-finite/TwoRows.md). The slot list, collision equations, rank tests and treatment of order are the same. At size eight choose any free five in increasing order. Each remaining point causes a collision with that five. Up to cancellation there are 30 pair slots $x_i+x_j-x_k$ with three different indices and ten complementary triple slots $S(Q)-2x_i-2x_j$ with $i\ne j$. Choose any three of these 40 slots, without imposing an order on the extra labels.

For completeness, any eight distinct integers contain a free five. Any five contain a free four, since among four ordered entries only the outer and inner pair sums can agree and deleting either of the first two of five cannot give this equality twice. A seven-set without a free five must therefore split $4+3$, with its four points of the form $0,p,q,p+q$ after translation, $0<p<q$. For any pair from the other three, its distance is $p$ or $q$, or its sum is $p+q$. To see this, if the two distances $p,q$ are avoided, pick a diagonal of the four with different length from the distance. The two triples containing that diagonal have only its pair sum in common. On adjoining the pair to either triple, a collision must use both points by parity, and the distance rules out using them on different sides. If there is no pair of sum $p+q$, the three are a progression of step $p$ with $q=2p$ and give a free five together with $0,3p$. Otherwise center the four at zero. The third point has distances $p$ or $q$ from each of a symmetric pair. Unequal distances put it among the four, so the third point is zero. Every such seven is symmetric. Deleting two different interior points in turn from an eight-set would give symmetric seven-sets with the same extremes and different totals, which is impossible.

For each surviving family of linear forms, the lists are computed as vectors on a basis of its nullspace. The degree-two list consists of the pair sums and $S(Q)-2i-j$ for distinct $i,j\in Q$. The other two lists are $S(Q)-i$ and $S(Q)-i-j$ respectively, with repetition allowed in the last. Intersect the lists in the definitions, using (1) as well at sizes twelve and thirteen. Stop once the required bounds hold. Only the rows used to start or strictly decrease an intersection matter.

A specialization may invalidate a selected five by a pair-sum equality or destroy a required disjointness by a new cross-list equality. The program restricts to each such equation. It also records every equality between a value removed at a strict decrease and a member of the list that removed it. Outside these equations every surviving value of a specialized intersection comes from a surviving original value. Indeed follow a representative in the starting list until its first removal. If it were still present after specialization, it would satisfy a recorded equation. Each restriction increases rank, and the tests are repeated on the smaller space. At rank three only scale and translation remain. A failed upper bound aborts the program.

## Replay

~~~sh
sh check.sh
sh check.sh alternative
sh replay.sh
~~~

The first two runs process the free fives in opposite orders. Each must complete all 28,041 patterns, with assertions and the undefined-behavior sanitizer enabled. See the [default log](lists.log) and [reverse traversal](alternative.log). [Degree.lean](Degree.lean) proves the common-value count given the list alternatives, the numerical table from the input inequalities and the modular alternatives on six points. Its [kernel log](degree.log) lists the dependencies. The unbounded enumeration, its coverage and the cycle argument are outside Lean.

The residue framework and review problem come from NoelSilva, including Notes S through V. Tanmay Patil directed this work. OpenAI Codex produced the proofs, software and notes. Code is licensed under MIT and text under CC BY 4.0.
