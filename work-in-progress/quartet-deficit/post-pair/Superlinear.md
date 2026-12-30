# A superlinear deficit for arbitrary irredundant quartet families

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

This proof combines the tensor projection method of [Tensor-transitions.md](../post-dual/Tensor-transitions.md) with the sparse-square interpolation bound of [Sparse-squares.md](Sparse-squares.md). The last step uses the actual four labels of each quartet. That feature matters because the analogous statement for abstract tree spaces of rank one modulo a kernel is false, as in [Multiplexed-tree-lines.md](../post-dual/Multiplexed-tree-lines.md).

A quartet family on $n$ labels is **irredundant** if, for every member, some binary tree displays all the other members and fails this one. No common display is assumed. In particular every minimally incompatible family qualifies. All logs are binary, and $\log^* n$ denotes the least number of iterations to reach at most one.

**Proposed theorem.** Every irredundant quartet family $\mathcal Q$ satisfies
$$
 \binom n2-|\mathcal Q|\ \ge\ (1-o(1)) n\log^* n .
$$
In particular the loss from the leading term is superlinear, without any assumption on the pairs being compared. This gives a lower bound on the loss. It leaves a gap to the $n\log n+O(n)$ loss achieved by explicit families.

## 1. The symmetric coordinate space

All linear algebra in the main proof is over $\mathbb F_2$ unless indicated. Put $X=\mathbb F_2^n$ with one coordinate per label, and identify subsets with their indicators. Write $x^2=x\otimes x$ and let $\mathrm{Sym}(X)$ denote the space of symmetric matrices **including** the diagonal. The functional of $q=ab\mid cd$ is
$$
 \ell_q(Z)=Z_{ac}+Z_{ad}+Z_{bc}+Z_{bd}.
$$
On $x^2$ this equals $(x_a+x_b)(x_c+x_d)$, the indicator that the cut crosses both pairs.

Choose a private binary tree $T_q$ for each $q$. In this tree the two paths of $q$ intersect in a nonempty path $P_q$ of positive length, since a meeting at just one vertex would require degree four. Every edge on this path gives a square evaluating to one at $q$ and zero at the other tests. All other edge cuts evaluate to zero everywhere. Choose one path edge and one of its sides $w_q$. The functionals are independent, with common kernel $\mathcal K$ of dimension
$$
 d=\binom{n+1}2-|\mathcal Q|.
$$
Every symmetric matrix admits the expansion
$$
 Z\in \sum_{q\in\mathcal Q}\ell_q(Z) w_q^2+\mathcal K.               \tag{1}
$$

Assume $d\le C n$ for some positive integer $C$. We will bound $n$ in terms of $C$. Put $b=C+8$, $K=b^2$. First quotient $X$ by the constant vector. In the resulting space, whenever the image $D$ of $\mathcal K$ violates
$$
 \dim(D\cap(U\otimes V+V\otimes U))\le K\dim U\qquad(U\subseteq V),  \tag{2}
$$
quotient further by such a subspace $U$, on both factors. Each step spends more than $K$ dimensions of the kernel image per dimension of the factor. Denote the final quotient by $\pi:X\to V$, with kernel $H$. Then
$$
 \dim H\le1+d/K\le n/b
$$
as soon as $n\ge b^2$, which we assume. Write $D=(\pi\otimes\pi)\mathcal K$.

Keep also the following space, using the projection on just the first factor,
$$
 J=(\pi\otimes 1)\big(\mathcal K\cap\ker(\pi\otimes\pi)\big)
       \subseteq V\otimes H,\qquad \dim J\le d.                    \tag{3}
$$
If $s^2+t^2\in\mathcal K$ and $\pi s=\pi t=x$, then $s+t\in H$ and $x\otimes(s+t)\in J$.

## 2. The ordinary projected paths

Write $B=\{a\in V:a^2\in D\}$. By [Sparse-squares.md](Sparse-squares.md), $|B|\le1+K^{2K+2}n$ and there are only $O_K(n)$ quadruples of distinct elements of $B$ with zero sum. We first ignore a set of tests whose **projected squares** $(\pi w_q)^2$ span at most $E(K)n$ dimensions. Here $E(K)$ is a constant depending only on $K$.

On consecutive edges of $P_q$, the projected sides can be written $x,x+a$, where $a$ is the projected branch of the third edge at the common vertex. The side convention disappears under projection since constants die. We have $a\in B$, and $x\otimes a+a\otimes x\in D$ by subtracting the two active squares and the square of that third branch. For fixed $a\ne0$ the possible $x$ lie in a space of dimension at most $K+1$ by (2) and the kernel $\langle a\rangle$ of this linear map. Thus the projected squares of tests with a change somewhere along the path span at most $2^{K+1}|B|+d$ dimensions. Indeed one may use the square next to such a change, since every other active square of that tree differs from it by an element of $D$. Ignore these tests.

The remaining paths have constant projected vector $x=\pi w_q$. Ignore $x=0$ as well. At the two ends of $P_q$ there are four disjoint nonempty branches, two per end. All their vectors project into $B$. The sum at either end is $x$. Different unordered representations of this nonzero sum require four distinct vectors. The repeated-sum bound thus lets us ignore these cases too, at an additional cost of $O_K(n)$ dimensions.

For every remaining test call the end branches $A,B',A',B''$ with $A,B'$ at the first end and $A',B''$ at the other, chosen so that
$$
 \pi A=\pi A'=p,\qquad \pi B'=\pi B''=q',\qquad x=p+q'.
$$
Define the two disjoint subsets
$$
 U=A\cup A',\qquad W=B'\cup B''.
$$
Both belong to $H$. By (3), using first the paired off-path branch cuts and then the extreme path cuts,
$$
 p\otimes U,\qquad q'\otimes W,\qquad x\otimes(U+W)\ \in J.         \tag{4}
$$
The extreme cuts are $A\cup B'$ and $A'\cup B''$, including when the path consists of one edge.

Here one may take $E(K)=K^{20K}$ for $K\ge 81$. In detail, Section 4 of Sparse-squares.md gives at most $(3\cdot2^K(4L)^3+2^K)|B|$ unordered exceptional quadruples with $L=K^{2K+2}$. Each has at most three sums. Use $|B|\le1+Ln$, $d\le Cn$ and the transition cost above.

## 3. Using the quartet labels

For fixed ordered $U,W$, each remaining test has one endpoint label in each of the four end branches. Thus either its two prescribed pairs lie one in $U$ and one in $W$, or both pairs join $U$ to $W$. Call the latter tests crossed.

**Crossed tests.** For each fixed ordered $U,W$ there are at most $n$ crossed tests of this group.

Indeed any crossed test $u_1v_1\mid u_2v_2$, $u_i\in U$, $v_i\in W$, evaluates to zero on the squares of $A,A'$ from **every** chosen tree in this group. Therefore $u_1,u_2$ are separated by $A,A'$. In the same way $v_1,v_2$ are separated by $B',B''$. On the extreme cut $s=A\cup B'$ the crossed functional consequently equals just $s_{u_1}+s_{v_1}$, since both pair differences are equal. Taking these evaluations between the crossed tests and their chosen trees gives an identity matrix factoring through $n$ coordinates, proving the claim.

For a subspace $H_0\subseteq H$, partition the original labels into atoms by equality of all their coordinates on $H_0$. There are at most $2^{\dim H_0}$ atoms. If $U,W\in H_0$ and the test is not crossed, its functional vanishes on **every** matrix supported on a single atom times itself. In fact the functional uses only entries between the two disjoint sets $U,W$, each a union of atoms.

This assertion concerns the functional, independently of its private tree. Thus in (1) all these terms disappear when the input is supported on one atom. This is stronger than only saying that the projected squares in these terms have no mixed contribution inside an atom.

## 4. A rank estimate for directions outside a subspace

We use the following linear estimate for any finite collection of pairs $(x_i,h_i)$ with $h_i\ne0$. If
$$
 x_i\otimes h_i\in J'\subseteq V\otimes H',\qquad
 \dim(J'\cap(V\otimes B_0))\le k\dim B_0\quad(B_0\subseteq H'),
$$
then
$$
 \dim\langle x_i^2\rangle\le k\dim J'.                              \tag{5}
$$
The positive real number $k$ need not be an integer.

Here is a proof by the product argument in Section 3 of Sparse-squares.md. On the index set take the spaces $\mathcal X,\mathcal B$ of linear evaluations of the $x_i,h_i$ respectively, over an infinite field extension. Product spaces are spans of pointwise products. Their dimensions are unchanged by extension. On every nonempty subset of the indices, $\dim(\mathcal X\mathcal B)\le k\dim\mathcal B$ since the product dimension equals the rank of the indicated tensors and the binary span of the $h_i$ can serve as $B_0$.

Choose nonzero $L\subseteq\mathcal B$ minimizing $q_0=\dim(L\mathcal X)/\dim L\le k$. Then $\dim(L\mathcal X^2)\le q_0\dim(L\mathcal X)$ by the product argument. On the support of $L$, multiplication by a generic member of $L$ is injective. So the dimension of $\mathcal X^2$ there is at most $k\dim(L\mathcal X)$. On its complement the dimension of $\mathcal B\mathcal X$ drops by at least $\dim(L\mathcal X)$. Inducting on the number of indices yields $\dim\mathcal X^2\le k\dim(\mathcal B\mathcal X)$, as desired.

Given $H_0\subseteq H$, quotient the second slot of $J$ by $H_0$ and then successively by any subspace violating the one-sided sparsity hypothesis of (5). This produces $H_1\supseteq H_0$ with
$$
 \dim H_1\le\dim H_0+d/k
$$
such that $J'$ in $V\otimes(H/H_1)$ satisfies that hypothesis. For any remaining test with $U,W$ not both in $H_1$, (4) gives $x\otimes h\in J'$ for a nonzero $h$. Use the residue of $U+W$ if nonzero. Otherwise their common residue is nonzero and adding the first two tensors gives the assertion. Thus by (5) the projected squares of all these tests span at most $kd$ dimensions.

## 5. Iterating the rank cost

Start with $H_0=0$ and a bound $T_0=0$ on its dimension. At stage $j$ suppose $\dim H_j\le T_j$. Set
$$
 r_j=2^{T_j},\qquad k_j=\frac{n}{1000 b^3 r_j^2},
 \qquad T_{j+1}=T_j+1000 b^4 r_j^2.
$$
Use Section 4 with $k=k_j$ and $H_j$ as the initial subspace to obtain $H_{j+1}$ of dimension at most $T_{j+1}$. Put $J_j=J\cap(V\otimes H_j)$.

Let $R$ be the span of the vectors $x$ of remaining tests with both $U,W\in H_{j+1}$ but not both in $H_j$. Each such $x$ occurs with a nonzero second factor in the image of $J_{j+1}$ modulo $V\otimes H_j$, by exactly the two cases of (4) used in Section 4. Hence
$$
 \dim R\le\dim J_{j+1}-\dim J_j,
$$
since independent first factors paired with nonzero second factors give independent tensors.

Write $\rho:X\to V/R$ for the composite projection. Use (1) with $Z$ supported on any one atom of $H_j$, and project both factors by $\rho$. The surviving matrices over **all** these atoms together lie in a space of dimension at most
$$
 d+ E(K)n + r_j^2 n + k_j d.                                     \tag{6}
$$
The first term is the original kernel, the second the exceptional projected squares of Section 2. The third is from the crossed tests with old $U,W$, by Section 3. All other old tests vanish as functionals on these inputs. All newly accounted tests vanish after projection by $R$, and the last term bounds the tests still outside $H_{j+1}$.

If $\dim R<(1-2/b)n$, then $\dim(V/R)>n/b$. The images of the coordinate spaces of the at most $r_j$ atoms together span the quotient. One of these images thus has dimension greater than $n/(br_j)$. Its symmetric matrices have dimension greater than $n^2/(2b^2 r_j^2)$, and all are projections of matrices supported on that atom. This contradicts (6) whenever
$$
 n\ge 1000 b^2 r_j^2(C+E(K)+r_j^2).
$$
Thus each such stage spends at least $(1-2/b)n$ dimensions of $J$. Taking stages $j=0,\ldots,C+2$ would spend more than $Cn$ dimensions since $(C+3)(1-2/(C+8))>C$. We conclude
$$
 n<1000 b^2 r_{C+2}^2(C+E(K)+r_{C+2}^2).                          \tag{7}
$$
The same bound holds trivially if $n<b^2$.

## 6. Size of the bound

For $j\ge1$, $T_j\ge1000b^4$ and $4T_{j+1}\le 2^{4T_j}$. Hence $\log^*(4T_{C+2})\le C+1+\log^*(4000b^4)$. Also $E(K)\le2^{T_1}$ and the right side of (7) is at most $2^{8T_{C+2}}$. It follows that
$$
 \log^* n\le C+O(1+\log^* C).
$$
Taking $C=\max(1,\lceil d/n\rceil)$ gives $d\ge (1-o(1))n\log^*n$. For instance the conclusion is immediate if $C>\log^*n$, and otherwise the loss in the coefficient is $O((1+\log^*\!\log^* n)/\log^* n)$. Subtracting the diagonal dimension $n$ proves the stated theorem.
