# Erdős 963 through 511

> Reading copy from [Erdos963-balanced.zip](Erdos963-balanced.zip). Code links to the archive refer to files inside it. Run the reproduction commands in the extracted directory.

Let $f(n)$ be the minimum, over $n$ distinct real numbers, of the largest size of a dissociated subset. A set is dissociated if all subset sums are different. The following finite results combine the [equal-size classification](BalancedSets.md) with the separate **Erdos963-cores** package and the examples for seven, eight and nine.

$$
f(n)\ge\lfloor\log_2 n\rfloor\quad(1\le n\le511),
$$
$$
f(n)=7\quad(112\le n\le173),\qquad f(n)=8\quad(256\le n\le329).
$$

This is a computer-assisted argument. The final numerical implications and a bounded classification are formalized in Lean. The reductions from arbitrary sets and the exhaustive searches for unbounded families are separate. The argument does not settle [problem 963](https://www.erdosproblems.com/963) for all $n$.

**Prior work.** The four residues, degree lists, grid bounds, and several of the case arguments below come from [NoelSilva, edition AE, parts S–U](https://github.com/sivouyair/erdos-963-dissociation/blob/main/audit/AE/Erdos963_AE.pdf). That draft proposes stronger bounds, including a result at 512. This note provides a separate route to 511. It uses the eight equality cases at 22, an increasing greedy search, a two-row test and weaker local inequalities. We do not assume the draft's numerical bounds or claim priority for the range.

## Notation and inputs

Write $D_j(T)$ for the values of signed combinations of $T$ with coefficients $-1,0,1$ summing to $j$. This sum of coefficients is called the degree. Write $S(T)$ for the total of $T$. A set is free if different subsets of the same size have different sums. A nontrivial degree-zero relation is exactly an obstruction to freedom.

To split a finite integer set, subtract its minimum and divide by the gcd of the differences. Split the resulting integers by parity. A free selection on one side extends by any one point on the other. In the original coordinates this split has sides $\alpha,\alpha+g$ modulo $2g$, where $g$ is the gcd. Translation by $x$ shifts degree-$j$ values by $jx$.

The companion argument gives the bounds 7, 13 and 22 on the sizes of sets with no free five, six and seven respectively. With no free eight the bound is 44 by splitting. A set of size 13 without a free six is an arithmetic progression. There are at least two free fives of different total in any set of at least nine without a free six. Indeed both sides have at most seven points, the larger has at least five and the smaller has at least two. Append two different points in turn to a free four on the larger side.

### Three tests on a set without a free six

For a free five $Q$ define $A_Q=D_2(Q)$, $B_Q=D_4(Q)$ and $C_Q=D_3(Q)$. The middle list consists of the five four-term sums. The last list consists of the values $S(Q)-i-j$ for $i,j\in Q$, allowing repetition.

**1. Common values.** In a set of at least nine without a free six, at most five numbers belong to $C_Q$ for every free five $Q$. It suffices to take nine points. The [intersection calculation](Erdos963-balanced.zip) extends the greedy search in the first note. Begin with the list for the original free five. Intersect it with each formally free five's list until fewer than six values remain. At each strict reduction record two kinds of exceptions.

- A pair-sum equality can make the five cease to be free.
- Each discarded value may coincide with an entry of the list that discarded it.

Outside these nonzero equations, no extra value can be common after specialization. Each equation lowers the dimension and the test is repeated. With two parameters after translation, one equation fixes the direction. Unless a five degenerates, if $r<6$ entries remain, at least $6-r$ distinct discarded entries must be recovered in the same direction. The program counts each entry at most once per direction. It uses all 1,287 initial patterns, including the two possible signs when needed. The [output](i9sharp.log) excludes six common values.

**2. Single-row test.** Let $W$ have $u=11,12,13$ elements and no free six. There is no pair of values $n,z$ such that every free five $Q$ in $W$ satisfies $n\in C_Q$ or $z\in B_Q$.

**3. Two-row test.** On the same $W$, consider pairs of free fives $Q,R$ satisfying
$$
|B_Q\cap B_R|+|C_Q\cap C_R|<11.
$$
No number belongs to $C_Q\cup C_R$ for every such pair. Consider numbers $s$ for which some fixed $\ell$ satisfies, on every such pair,
$$
s\in A_Q\cup A_R\quad\text{or}\quad \ell\in B_Q\cup B_R.
$$
There are at most $L_u$ such values, with $(L_{11},L_{12},L_{13})=(18,14,8)$.

[filter.py](Erdos963-balanced.zip) proves tests 2 and 3 using the families from the first note. For test 2, whenever $n$ misses the current list intersect the remaining choices of $z$ with $B_Q$. For test 3 do the same on unions for each pair, and intersect the unions of the $C$ lists separately. A default entry represents values never yet seen. One may stop on reaching an upper bound because every new constraint only removes possibilities. Each equality concerns two forms of the same degree, using at most five terms each. Thus the plane argument requires the smaller box $1\le u'\le5h$, $|v'|\le5w$ for the projection coefficients. This covers all changes of freedom and list membership. See the [test output](filter15.log).

## Two elementary estimates

**Grid bound.** If $X\times Y$ is covered by $p$ lines of fixed sum and $q$ of fixed difference, multiply their linear equations. The homogeneous part of top degree is $(x+y)^p(x-y)^q$ up to sign. A coefficient of $x^i y^j$ with $i+j=p+q$, $i<|X|$ and $j<|Y|$ must vanish. To see this, restrict to $i+1$ and $j+1$ entries respectively and reduce by the two monic polynomials vanishing on those coordinates. Every reduction lowers total degree, so that coefficient is unchanged. The reduced polynomial vanishes on the grid and has degree at most $i$ and $j$ in the respective variables, hence is zero by univariate interpolation twice.

For $(p,q)=(15,2)$ no top coefficient vanishes, giving $|X|+|Y|\le18$ when both are nonempty. For $(21,1)$ the only missing coefficient is at index 11, giving $|X|+|Y|\le24$. Interchanging sums and differences is harmless, by negating one coordinate. Add extra lines if needed to reach these counts.

**Five-term sums.** Let $U$ have $u\ge14$ entries without a free seven. The common degree-five values over its free sixes number at most six for $u=14$, and at most $\max(0,19-u)$ for $u\ge15$. For the first claim take one free six. For the second, split $U$ into sides of sizes $e\ge f$, both at most 13. Fix a free five $Q$ on the side of size $e\ge8$ and append any $t$ of the other side. The degree-five values are $S(Q)$ and $t+B_Q$, in opposite normalized parities. In the first parity there is at most one common value, and none if $e\ge9$ by the different totals. In the other, a common set $Z$ satisfies $Z-\{t:t\text{ on the other side}\}\subseteq B_Q$. If nonempty this forces $|Z|\le6-f$ by the ordered sumset bound. For two finite nonempty real sets that bound follows by adding the first set in increasing order to the least element of the second, then continuing from the last term by increasing the second coordinate. If $e=8$ then $f\ge7$, which settles this case too.

## Four classes

Take a set of distinct positive odd integers with no dissociated $k+1$, for $k=6$ or $7$. Change signs individually to make every integer 1 modulo four. This preserves dissociation, since sign changes just permute the possible signed relations. Write $A,B,C,D$ for the classes modulo 16 in cyclic order $r,-3r,9r,5r$, initially $r=1$, and $a,b,c,d$ for their sizes. Every rotation obeys the same restrictions. Within one class on at most eight points a zero relation must have degree zero, by reduction modulo 16.

### A bound for two consecutive classes

We will use $a+b\le30$ in the following cases.

- $k=6$, $a\ge19$.
- $k=7$, $a\ge19$, $c\ge15$.

In both cases $A$ has no free seven. This is immediate for $k=6$. For $k=7$ a free seven in $A$ would require each opposite point to be the negative of its total by its residue. Hence $19\le a\le22$. Split $A$ into $U,V$ with $u\ge v$, both of size at most 13, so $v\ge6$. For any free five $Q$ in $U$ and any $t$ in $V$, the set $E=Q\cup\{t\}$ is a free six.

For $p\in B$ call $-p\in D_3(E)$ a direct representation. For $k=6$ it is required, by the residue of $p$. For $k=7$, if it fails, every $x\in C$ must satisfy
$$
p-x\in D_4(E)\quad\text{or}\quad p+x=S(E).
$$
Indeed $x$ alone would need degree $-7$ on six points. The other possibilities have degrees $-3,4,6$ for $p,p-x,p+x$ respectively.

**When $u\ge11$.** Fix $p,t$. For two fives $Q,R$ failing to give a direct representation, the two degree-four lists on adjoining $t$ must have at least $c-2\ge13$ common values in the $k=7$ case, since the sum alternative costs at most one value per list. But
$$
D_4(E)= B_Q\ \cup\ (t+C_Q)\ \cup\ \{S(Q)-t\}.
$$
The first part has one normalized parity, the last two the other. Thus the intersection size is at most $|B_Q\cap B_R|+|C_Q\cap C_R|+2$. In particular every pair used in test 3 has a direct representation on at least one row. For $k=6$ this also holds, since every row is direct.

The representations omitting $t$ have the normalized parity of $U$ in degree three. Those using $t$ have the other parity. By the first assertion of test 3, $-p$ cannot always be represented on at least one row per pair by omission. It therefore belongs to the parity using $t$. On each pair we must have $s=-p-t$ in the union of the $A$ lists or $\ell=-p+t$ in the union of the $B$ lists. Hence all $s$ as $p,t$ vary belong to a set of size at most $L_u$. If $b>0$ this gives $b+v-1\le L_u$, so $a+b\le u+L_u+1\le30$.

**When $u\le10$.** Both sides have at least nine entries. For each fixed $p,Q$ there is at least one $t$ giving a direct representation. Otherwise in the $k=7$ case remove from $C$ the at most five $x$ with $p-x\in B_Q$. For all remaining $x$ and every $t$, the alternatives become
$$
x+t\in p-C_Q\quad\text{or}\quad x-t=\pm(p-S(Q)).
$$
The two axis sizes sum to at least $15-5+9=19$, contradicting the first grid bound. This proof works in either direction of the split. The degree-three parity of $-p$ selects a side. Take $Q$ there and append a point from the opposite side. A direct representation must omit the appended point. Test 1 then gives at most five values per side. Thus $b\le10$, proving the desired bound.

## Finishing the two counts

For $k=6$, every class has size at most 22. A free six in $A$ forces $c=0$ and $d\le6$ by degrees $-7$ and 5. Such a six exists if $a\ge14$. If $a\ge15$ and $d>0$ the five-term estimate gives $a+d\le19$.

If $c>0$ there is no free six in $A$. For each free five $Q$ there, $p\in B$ and $x\in C$, the only possibilities are $-p\in C_Q$ or $p-x\in B_Q$. The sum alternative has degree six on just five points. Test 2 now gives $b=0$ when $a\ge11$. For $c\ge6$ the second possibility cannot cover all $x$, so $-B$ is in every $C_Q$. Hence $b\le5$ if $a\ge9$.

When $a\ge8$ and $c\ge6$, also $b\ne13$. Indeed a free six in $B$ would force its preceding class to have at most six elements. Thus if $b=13$, $B$ is an arithmetic progression. Taking one free five $Q$ in $A$ gives thirteen consecutive terms of a progression among the fifteen pair sums with repetition on $Q$, after a reflection and translation. For any two entries $i,j$ of $Q$ their difference must be a multiple of the step and at most twelve steps in magnitude. Otherwise each of the three other entries $z$ gives at least one of $i+z,j+z$ outside the progression. That would leave only twelve pairs to cover thirteen values. Normalize $Q$ to start at zero with step one in this enclosing lattice. Testing the $\binom{12}4$ choices of the remaining entries in [arithmetic.py](Erdos963-balanced.zip) excludes the progression.

For $k=7$ each class has size at most 44. When $a\ge23$, a free seven gives $c\le1$ and $d\le28$. Degree five on a seven consists of 21 five-term sums and seven totals with one sign reversed.

If $a\ge27$ split into sides of sizes $u\ge v$, each at most 22 without a free seven. Now $u\ge14$. Take a free six $E$ there and append an element $t$ of the other side. Each $z\in D$ must be of degree five. In the parity omitting $t$, the five-term estimate gives at most six options if $u=14$, otherwise at most $\max(0,19-u)$. In particular this contribution plus $u$ is at most 22. If $v\ge14$ apply the same estimate on the other side for the remaining parity. If $v<14$, each remaining $z$ must instead satisfy $z-t\in D_4(E)$ or $z+t=S(E)$ for all $t$. The degree-four list has at most $15+6=21$ elements. The second grid bound gives at most $24-v$ options. In either case $a+d\le46$.

The [numerical check](Erdos963-balanced.zip) rotates these restrictions four ways. Its [Lean counterpart](Stronger.lean) proves the implications for any four natural numbers satisfying the displayed restrictions. Total sizes are at most **33** for $k=6$, **72** for $k=7$. These upper bounds need not be attained.

## From odd examples to real sets

Let a primitive set of positive integers have no dissociated seven. The 23-point theorem of the **Erdos963-cores** package implies that 23 or more evens force the total size to be at most 44. Otherwise at most 22 evens and 33 odds give at most **55**. In a primitive example without eight, seven dissociated evens could be extended by an odd element. Thus there are at most 55 evens and 72 odds, giving at most **127**. The rational approximation from the [first note](BalancedSets.md) applies to unrestricted equalities as well, preserving positivity.

An $n$-element real set has at least $\lfloor n/2\rfloor$ distinct positive magnitudes. Choose one sign for each. Conversely one may adjoin all negatives and zero to a positive example without increasing dimension. Thus 112 real elements force seven and 256 force eight. The 86-element and 164-element positive examples in the **Erdos963-eight** and **Erdos963-constructions** packages rule out eight through 173 real elements and nine through 329. The earlier table in **Erdos963-cores** gives the positive thresholds $1,2,4,7,14,25$ for dimensions one through six. The real thresholds are consequently no greater than $2,4,8,14,28,50,112,256$, which proves the asserted inequality through 511.
