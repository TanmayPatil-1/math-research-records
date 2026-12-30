# Binary vectors whose squares lie in a sparse tensor space

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

Let $V$ be a finite-dimensional vector space over $\mathbb F_2$ and $D\subseteq V\otimes V$ a subspace. Put
$$
 L(U)=U\otimes V+V\otimes U
$$
for $U\subseteq V$. Suppose for a positive integer $K$ that
$$
 \dim(D\cap L(U))\le K\dim U\qquad(U\subseteq V).                     \tag{1}
$$
Define $C=\{x\in V:x\otimes x\in D\}$, including zero.

**Theorem.** For every $A\subseteq C$,
$$
 |A\setminus\{0\}|\le K^{2K+2}\dim\langle A\rangle.                  \tag{2}
$$
There are only $O_K(|C|)$ quadruples of distinct elements of $C$ whose sum is zero. In particular there are only $O_K(\dim V)$ unordered pairs of distinct points with a second representation of their sum.

A same-factor quotient satisfying (1) always exists with cost at most $\dim D/K$. Indeed if (1) fails, quotient by such a subspace on both sides. The loss in dimension of $D$ exceeds $K$ times the dimension lost on the factor. Iterate. The original space need not be symmetric. This has an application to the transition argument in [Tensor-transitions.md](../post-dual/Tensor-transitions.md), explained at the end.

## 1. Extending the two-sided sparsity bound

Over the algebraic closure of $\mathbb F_2$, (1) holds with $2K$ in place of $K$. Here and below the same name denotes a scalar extension. A one-sided descent by supermodularity does not immediately apply to the two-sided space $L(U)$. Instead use weighted flags.

Assign a nonnegative real weight $\alpha_i$ to each vector in a basis of $V$. Its flag consists of the subspaces spanned by vectors of weight at least $t$ for each real $t$. Give the basis tensors weights $\alpha_i+\alpha_j$, and write $H_t$ for their span at weights at least $t$. This space depends only on the weighted flag, since it equals the sum of all tensor products of flag subspaces with thresholds adding to at least $t$. Define
$$
 w(\alpha)=\int_0^\infty \dim(D\cap H_t)\,dt.
$$
In any fixed adapted basis $w$ is the minimum of finitely many linear functions of the basis weights. Specifically choose $\dim D$ basis tensor coordinates whose restrictions to $D$ are independent, and minimize their total weight. At every threshold $t$, at least $\dim(D\cap H_t)$ of the selected coordinates must have weight at least $t$. The greedy choice in increasing order of weight achieves this simultaneously, since the coordinate restrictions of weight less than $t$ have rank $\dim D-\dim(D\cap H_t)$. Integrating gives the formula.

Over all weighted flags with $\sum_i\alpha_i^2\le1$ maximize
$$
 w(\alpha)-2K\sum_i\alpha_i.
$$
A maximum exists since the possible collections of independent coordinate sets are finite, and each resulting continuous objective is maximized on a compact set of weights. If the maximum is positive, its weighted flag is unique. In fact any two flags have a common adapted basis. One can choose it by taking successive complements in all intersections of the two filtrations, modulo the sums of intersections smaller in one coordinate. In this basis the objective is concave, by the minimum formula. Two distinct maximizing assignments must have norm one by positive homogeneity. Their average would have norm strictly less than one and still give at least the positive maximum. Rescaling gives a contradiction.

The unique maximizing flag in this case is fixed by binary Frobenius, since $D$ is defined over the binary field. Its subspaces descend to that field, for example by uniqueness of reduced row echelon form. At threshold $t$ every basis tensor of weight at least $t$ has a factor of weight at least $t/2$. Thus $H_t\subseteq L(U_{t/2})$ with $U_{t/2}$ the corresponding flag subspace. The binary hypothesis, valid after extension for every descended subspace, gives
$$
 w(\alpha)\le K\int_0^\infty\dim U_{t/2}\,dt=2K\sum_i\alpha_i,
$$
a contradiction. Hence the maximum is zero. Giving a subspace $U$ weight one and its complement zero, and rescaling if necessary, now shows that $\dim(D\cap L(U))\le2K\dim U$ for every subspace over the algebraic closure.

## 2. An interpolation degree bound

On $C\setminus\{0\}$ the evaluations of the positive-degree monomials of degree at most $2K+2$ span all functions. Suppose otherwise. There is a nonempty binary subset $Y\subseteq C\setminus\{0\}$ on which all those monomials sum to zero. Choose the least positive integer $d$ with
$$
 \Omega=\sum_{x\in Y}x^{\otimes d}\ne0.
$$
Such a degree exists since a point indicator at a nonzero binary vector is a polynomial with zero constant term. We have $d>2K+2$. The tensor $\Omega$ is symmetric and alternating. Indeed a coordinate with repeated indices reduces to a lower-degree moment since binary entries square to themselves. A symmetric multilinear form in characteristic two with those coordinates zero vanishes whenever two arguments are equal. This persists after extending scalars.

Over the algebraic closure contract $d-2$ slots of $\Omega$ by linear forms $f_1,\ldots,f_{d-2}$ to produce a matrix $B$ of maximum possible rank $r>0$. Every such contraction belongs to $D$ since it is a linear combination of the prescribed squares. Write $U$ for the column space of $B$, also its row space by symmetry.

Replacing slot $j$ by an arbitrary linear form $h$ gives a matrix $B_j(h)\in D\cap L(U)$. Indeed $B+tB_j(h)$ has rank at most $r$ for every scalar $t$, by linearity in that slot. In a basis beginning with a basis of $U$ the initial $r$ by $r$ block of $B$ is invertible and all other entries vanish. The linear coefficients in the minors of size $r+1$ formed by adjoining one further row and column show that the bottom right block of $B_j(h)$ is zero. This is precisely membership in $L(U)$.

Contracting $B_j(h)$ by $f_i$ gives zero for every $i\ne j$ by alternation, and gives $B h$ for $i=j$ by symmetry. Thus the joint span of these matrices maps onto $U^{d-2}$ by the $d-2$ contractions. Applying Section 1 gives
$$
 (d-2)r\le\dim(D\cap L(U))\le2Kr,
$$
a contradiction. This proves the interpolation claim.

## 3. Bounding the number of evaluations

The following product argument is the one in [Tensor-transitions.md](../post-dual/Tensor-transitions.md), Section 3, iterated to more factors. Take a subset $A\subseteq C\setminus\{0\}$ and let $\mathcal U$ consist of linear evaluations on $A$ over the algebraic closure. Then $\dim\mathcal U=\dim\langle A\rangle$. Products of function spaces denote spans of pointwise products. We have
$$
 \dim\mathcal U^2=\dim\langle x\otimes x:x\in A\rangle
                \le K\dim\mathcal U
$$
by (1) applied to the binary span of $A$. This same bound holds on every subset. Since binary coordinate functions square to themselves, $\mathcal U\subseteq\mathcal U^2$.

For every integer $k\ge1$,
$$
 \dim\mathcal U^k\le K^k\dim\mathcal U.                              \tag{3}
$$
For nonempty $A$ choose a nonzero subspace $B\subseteq\mathcal U$ minimizing $q=\dim(B\mathcal U)/\dim B$, so $q\le K$. For any other function space $J$ we have $\dim(B\mathcal U J)\le q\dim(BJ)$. Indeed add basis elements $c$ of $J$ one at a time, and let $B_c$ consist of the $b$ for which $bc$ is already in the previous span of $BJ$. The increase on the right before multiplication by $q$ is $\dim B-\dim B_c$, and the increase on the left is at most $\dim(B\mathcal U)-\dim(B_c\mathcal U)\le q(\dim B-\dim B_c)$. Iterating gives $\dim(B\mathcal U^k)\le q^k\dim B$.

On the support of $B$, multiplication by one generic member of $B$ is injective. Hence the dimension of $\mathcal U^k$ restricted to this support is at most $K^k\dim B$. On the complementary subset the dimension of $\mathcal U$ drops by at least $\dim B$. Induction on the subset size proves (3). Taking $k=2K+2$ and using interpolation gives (2).

## 4. Bounding repeated sums

Fix $x\ne0$. If $a,a+x\in C$ and also $a_0,a_0+x\in C$, then
$$
 (a+a_0)\otimes x+x\otimes(a+a_0)\in D\cap L(\langle x\rangle).
$$
The linear map $y\mapsto y\otimes x+x\otimes y$ has kernel $\langle x\rangle$, so at most $2^{K+1}$ choices of $a$ are possible. Consequently in the hypergraph on $C$ consisting of unordered zero-sum quadruples of distinct elements, each given pair is contained in at most $2^K$ edges.

Write $L=K^{2K+2}$ and work inside any nonempty induced subhypergraph on nonzero points. At a vertex $a$ of degree $d_a$ one can greedily choose at least $d_a/(3\cdot 2^K)$ incident quadruples that are disjoint outside $a$. Indeed each chosen triple of partners eliminates at most $3\cdot 2^K$ choices. Sample points of the induced subhypergraph independently with probability $p=1/(4L)$. Each chosen partner triple lies in the sample with probability $p^3$, independently for the disjoint triples at $a$. Any success puts $a$ in the span of the sample. If every degree were at least $3\cdot 2^K p^{-3}$, each vertex would lie in that span with probability at least $1-e^{-1}>1/2$. But (2) gives at most $L$ times the sample size many nonzero points there, an expected fraction at most $1/4$ of the vertices. This contradiction proves a uniform bound on the minimum degree in every induced subhypergraph. Peeling vertices now gives $O_K(|C|)$ edges. Quadruples containing zero contribute only $O_K(|C|)$ more by the pair bound with zero fixed.

## 5. Application to symmetric split projections

Represent split indicators in a single binary vector space, and project their symmetric squares. Use $D$ containing the kernel images and the differences between all edges of a single private failure path. Quotient on both sides by the same subspace to obtain (1). At each projected active interior transition the consecutive vectors are $x,x+a$, with $a$ the third incident vector. We have
$$
 a\otimes a\in D,\qquad x\otimes a+a\otimes x\in D.
$$
Thus if $a\ne0$ the transition estimate in [Tensor-transitions.md](../post-dual/Tensor-transitions.md), Section 4, applies with the two factors equal. In particular there is no separate one-factor case in the symmetric setting. The lines with nonconstant vector along the path lie in a space of dimension $O_K(\dim D)$.

For a path with constant projected vector $x$, the four end branches have projected vectors $a,b,c,d\in C$ with $a+b=c+d=x$. The repeated-sum result shows that all but $O_K(\dim V)$ exceptional values of $x\ne0$ have $\{a,b\}=\{c,d\}$. These are equalities after projection. They need not be actual equalities of sets of leaves.
