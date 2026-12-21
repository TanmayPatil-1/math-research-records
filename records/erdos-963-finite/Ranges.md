# Two further ranges for the dissociation function

> Reading copy from [Erdos963-cores.zip](Erdos963-cores.zip). Code links to the archive refer to files inside it. Run the reproduction commands in the extracted directory. See [the strengthened estimates](Ranges511.md) for the later argument through 511.

Let $f(n)$ be the minimum, over sets of $n$ distinct real numbers, of the largest size of a subset with all subset sums different. The bounds below give $f(n)\ge7$ for $n\ge122$ and $f(n)\ge8$ for $n\ge306$. Combined with the 86-point and 164-point constructions, respectively, they give

$$
f(n)=7\quad(122\le n\le173),\qquad
f(n)=8\quad(306\le n\le329).
$$

The upper bounds use the separate construction checks. The lower bounds use the classifications in this package. These are finite results with computer assistance. No Lean formalization of the full ranges is claimed.

**Attribution.** The use of four classes modulo 16, the seven-point symmetric configuration and the degree intersections below draw on NoelSilva's [edition AE, parts S through U](https://github.com/sivouyair/erdos-963-dissociation/blob/main/audit/AE/Erdos963_AE.pdf). That project proposes stronger numerical estimates for the odd classes. Here we give a shorter route with looser odd estimates, using the preceding rigidity computations, a bound by counting distances, and an explicit four-variable enumeration. These ranges carry no priority claim.

## Affine independence for equal-size subset sums

Call a set *free* if different subsets of the same size have distinct sums. This is weaker than requiring distinct sums for all subsets. A free set has no nonzero signed relation with coefficients in $\{-1,0,1\}$ of total coefficient zero. Write $D_j(T)$ for the values of such signed combinations with coefficient total $j$, allowing any support.

For an integer set with at least two points, subtract its minimum and divide by the gcd of the differences. Its two parity classes are nonempty. A free set on one side stays free on appending any one point of the other side, by reducing a relation modulo two. This split is used also on sets whose original entries have the same parity.

A set with no free six has at most 13 entries. Indeed, from any 14 such integers $x$ one obtains 14 positive odd numbers $m+2x$ for every sufficiently large odd $m$. Each six already has a balanced relation. By the [14-odd classification](Rigidity.md) all these translates would be positive multiples of the same set. Their ratios of maximum to minimum vary strictly, a contradiction. Splitting into the two sides now bounds a set without a free seven by 26 elements, and one without a free eight by 52.

A set without a free five has at most seven elements. We need its structure at seven. Four distinct ordered points are not free exactly when their outer pair and inner pair have the same sum. Hence any five contain a free four. In the two-side split of a seven-set without a free five the sizes must be four and three. After translation the four are $0,p,q,p+q$ with $0<p<q$.

For two points of the other side either their distance is $p$ or $q$, or their sum is $p+q$. To see this, append the two to each triple of the four. A balanced relation must use both added points and two points of that triple. If their distance avoids $p,q$, choose one of the two diagonals $\{0,p+q\}$ or $\{p,q\}$ whose length it also avoids. The two triples through this diagonal have only the pair sum $p+q$ in common.

If no pair on the side of three has sum $p+q$, its three distances force an arithmetic progression of step $p$ with $q=2p$. Adjoining $0,p+q$ would then give a free five. Otherwise write the centered pair as $\pm r$ after translating the midpoint to zero. The remaining point cannot be at two different distances from the pair. Those distances would be $p,q$, placing it at one of the first four points. It is therefore zero and $r$ is $p$ or $q$. The three distinct positive radii are $(p+q)/2,(q-p)/2,r$, with one the sum of the other two. Thus the seven points are, up to translation,

$$
H=\{0,\pm u,\pm v,\pm(u+v)\},\qquad 0<u<v.
$$

An eight-set without a free five is impossible. Delete different interior entries. The resulting seven-sets would have the same midpoint and therefore the same total, although the deleted entries were different.

## Small degree-three intersections

For $W$ without a free six and with at least eight elements, put

$$
I(W)=\bigcap_{T\subseteq W,\ |T|=5,\ T\ {\rm free}} D_3(T).
$$

The following upper estimates suffice.

| Size of $W$ | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|
| Bound on $\lvert I(W)\rvert$ | 15 | 15 | 9 | 5 | 3 | 0 |

There is a free five, and its degree-three values come from ten triples and five choices of a negative term on all five. For the better bounds split $W$ into sides of sizes $p\ge q$, each at most seven. Let $P$ be a free four on one side and $t$ a point on the other. Writing $S$ for the sum of $P$, the degree-three list of $P\cup\{t\}$ is

$$
D_3(P)\ \cup\ (t+D_2(P))\ \cup\ \{S-t\}.
$$

After the normalization defining the split, the first list has the parity of the first side and the other lists have the opposite parity. Translating and scaling a set translates and scales degree-$j$ values by $j$ times the translation and the same scale, respectively.

For a side $R$, the intersection of the lists $D_3(P)$ over free fours has size at most three when $|R|=5$. Indeed, for $a<b<c<d<e$ deleting $a$ or $b$ gives at least one free four. The two equalities $b+e=c+d$ and $a+e=c+d$ are incompatible. Likewise deleting $d$ or $e$ gives at least one free four. The two free fours have different sums, so their four triple sums cannot give identical lists. Each list sums to three times the four-point total.

For a six-set $R$ without a free five the intersection is empty. Split $R$ again after normalization. In a $4+2$ split, use any triple from the symmetric four with either added point. A common triple sum of the first parity would have to be the sum of every triple of the four. In the other parity it must be the added point plus a pair sum present on every triple. Only the common diagonal sum works, and the added point varies. In a $3+3$ split call the sides $U,V$. A common value of the parity of $U$ must be $S(U)$. Using the fours consisting of $V$ and one point of $U$ forces $S(U)-U\subseteq S(V)-V$. These three-element lists are equal. Summing shows $S(U)=S(V)$ and then $U=V$, a contradiction. Interchange the two sides for the other parity. The same emptiness holds for seven by restriction.

If both sides of $W$ have at least five members, apply the last two paragraphs to each parity. This gives at most six for $5+5$, at most three for $6+5$ or $7+5$, and zero if both sides have at least six.

If a side has size seven, use its centered form $H$ above. Take the two free fours $P=\{-u-v,-v,-u,u\}$ and $-P$. They have disjoint triple-sum lists. The only positive degree-two value of $P$ is $u$, so $D_2(P)\cap D_2(-P)\subseteq\{0,\pm u\}$. Fixing $t$ leaves at most three common values plus the two possible exceptions $S(P)-t$ and $S(-P)-t$. This handles $7+3$ and $7+4$.

The remaining split at size ten is $6+4$. All common values must have the parity of the four-side. Fix a free four $P$ from the six-side and set $L=D_2(P)$, with $|L|\le10$. Suppose ten common values form a set $J$. For each $t$ of the four-side, at least nine members of $J$ belong to $t+L$. Each positive distance between two of these four points therefore occurs at least eight times as a difference in $L$. Take any three distinct such distances. They occur at most $1+2+7\cdot3=24$ times in total, by ordering $L$ and counting earlier neighbors of each point. Equality forces ten points. The first four then have all six distances among the chosen three, so they form an arithmetic progression. Indeed the three distances from the least point exhaust the list and are closed under positive differences. Each successive point must have earlier neighbors at all three distances, so the progression continues. The largest of the three distances occurs only seven times, a contradiction.

## Four residue classes

For a set of distinct positive odd integers with no dissociated $k+1$, where $k=6$ or $7$, choose individual signs so all numbers are $1$ modulo four. This preserves dissociation because it preserves signed relations. Group the resulting numbers in cyclic order by residues $r,-3r,9r,5r$ modulo 16, initially $r=1$. Write $A,B,C,D$ for the four classes and $a,b,c,d$ for their sizes. Rotating the letters simply replaces $r$ by $-3r$. Inside one class on at most eight elements, a signed zero relation necessarily has degree zero by reduction modulo 16. Thus $a\le26$ for $k=6$ and $a\le52$ for $k=7$.

**Restrictions when $k=6$.**

- If $a\ge14$, choose a free six in $A$. A point of $C$ would need degree $-7$ on it, which is impossible. A point of $D$ must be one of its six five-term sums. Hence $c=0$ and $d\le6$.
- If $a\ge19$, split $A$ into sides $U,V$ of sizes $u\ge v$. Each side has no free six, so $u\ge10$ and $v\ge6$. A free five $T$ of $U$ and any $t\in V$ give a free six. For $z\in D$, either $z=S(T)$ or $z-t\in D_4(T)$, which has at most five values. Vary $t$ to force $z=S(T)$. But $U$ has at least two free fives with distinct totals. Split $U$ again. Its larger side has at least five elements, and its smaller at least three since each has at most seven. Take a free four on the larger side and append two different points of the smaller side in turn. Thus $d=0$.
- If $c\ge6$, $A$ has no free six. For $y\in B$, $x\in C$ and a free five $T$ in $A$, a signed dependence requires $-y\in D_3(T)$ or $y-x\in D_4(T)$. In fact $x$ alone would require degree $-7$ and $y+x$ degree six. For fixed $y,T$ the second alternative covers at most five values of $x$. Consequently $-B\subseteq I(A)$ whenever $a\ge8$.
- If $a\ge21$, both sides of the split of $A$ have sizes in $[8,13]$. Every $-y$ for $y\in B$ must be a degree-three value on every free six in $A$. In a free six formed by a free five of $U$ and one element of $V$, using the element of $V$ changes the parity of the degree-three value in normalized coordinates. If the parity is that of $U$, the element from $V$ must be omitted. For the other parity interchange the sides. Thus $b\le |I(U)|+|I(V)|$.

**Restrictions when $k=7$.**

- If $a\ge27$, take a free seven in $A$. A point in $C$ can only be the negative of its total, so $c\le1$. A point in $D$ is a degree-five value. There are at most 21 five-term sums and seven signed sums with one negative term, so $d\le28$.
- If $a\ge40$, both sides of the split of $A$ have sizes from 14 to 26 and contain a free six. For $z\in D$, its normalized degree-five parity selects a side. Append a point of the other side to a fixed free six there. The appended point cannot be used in the representation of $z$, by parity. There are at most six degree-five values on each fixed six. Thus $d\le12$.
- If $c\ge23$, $A$ has no free seven. For $y\in B$ and $x\in C$, a free six $T$ in $A$ forces $-y\in D_3(T)$, $y-x\in D_4(T)$, or $y+x\in D_6(T)$. The last two options together cover at most $15+6+1=22$ values of $x$ for fixed $y,T$. Thus $-y$ is a degree-three value on every free six. For $21\le a\le26$ apply the same two-side argument used for $k=6$, giving $b\le |I(U)|+|I(V)|$.

The [finite count](Erdos963-cores.zip) rotates every restriction through all four positions. It starts with the largest class, tries every size consistent with these bounds, and gives at most 38 odd integers when $k=6$, and at most 92 when $k=7$. These are upper bounds from the restrictions, with no assertion that the maximizing counts are attainable.

[Counts.lean](Counts.lean) proves these last two arithmetic implications in Lean 4.33.1. It even suffices to weaken the split restrictions to 10 when the split total is at least 24 in the first problem, and 18 when it is at least 21 in the second. Those two table estimates are checked in Lean as well. The [replay log](counts.log) lists each theorem’s axioms. The reduction from actual sets to these numerical hypotheses is the mathematical argument above. To replay just the arithmetic from this directory, run

~~~sh
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o Counts.olean Counts.lean
LEAN_PATH="$PWD" leanchecker --verbose Counts
~~~

## Passing to arbitrary reals

For a primitive positive integer set with no seven, either it has at most 44 members or by the [23-point result](Cores.md) at most 22 evens. Thus it has at most $22+38=60$ members. For a primitive positive set with no eight, a dissociated seven in its even part would be extended by any odd element. There are at most 60 evens after rescaling and at most 92 odds. This gives 152 total. The finite real-to-integer argument in [the companion note](Rigidity.md) transfers both bounds to positive reals. A real set of size $2m$ has at least $m$ distinct positive magnitudes after removing zero and taking absolute values. Choosing one sign of each magnitude preserves dissociation. This proves the lower bounds stated above.
