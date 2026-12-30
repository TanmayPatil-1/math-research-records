# A short proof of the sparse-square estimate with a singly exponential constant

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

The following sharpens the constant in [Sparse-squares.md](../post-pair/Sparse-squares.md) and avoids its interpolation degree and code-product arguments for this purpose.

Let $V$ be an $n$-dimensional binary vector space, and let $D\subseteq V\otimes V$ satisfy
$$
 \dim(D\cap L(W))\le K\dim W,\quad
 L(W)=W\otimes V+V\otimes W
$$
for all binary subspaces $W$, where $K$ is a positive integer. Then
$$
 \left|\{x\in V:x\otimes x\in D\}\right|\le 2^{2K}(n+1).
$$

## A generic projection killing all supported tensors

Pass to the algebraic closure. The hypothesis holds there with $2K$, by the weighted-flag argument of Section 1 of [Sparse-squares.md](../post-pair/Sparse-squares.md). Replace $D$ by its subspace of symmetric tensors. There is a subspace $A$ of codimension at most $2K$ such that
$$
 D\cap (A\otimes A)=0.                                             \tag{1}
$$
If $n\le 2K$ we are done. Otherwise choose $t=2K$ linear forms $F=(f_1,\ldots,f_t)$ on $V$ maximizing the rank of
$$
 M_F:D\longrightarrow V^t,\qquad B\longmapsto (B f_i)_{i=1}^t .
$$
Suppose its kernel is nonzero. Among all maximizing choices and all members of their kernels choose $F,B$ for which $B$ has maximum matrix rank $r>0$. Write $W$ for the image of $B$.

For any $j$ and any linear form $g$, vary $f_j$ to $f_j+s g$, leaving all other forms fixed. The map $M_{F(s)}$ has constant maximum rank except for finitely many values of $s$, since a fixed maximal minor is nonzero at zero. There exists a rationally varying kernel element $B(s)$ regular at $s=0$ with $B(0)=B$. Indeed use that minor as pivot matrix and keep the free coordinates of $B$ fixed. Write $B_j(g)$ for the coefficient of $s$ in $B(s)$. The rank of $B(s)$ is at most $r$ by choice of $F,B$. In a basis beginning with a basis of $W$ the leading $r$ by $r$ block of $B$ is invertible and all other entries vanish. Taking the linear terms of its bordered minors shows $B_j(g)\in D\cap L(W)$.

Differentiating the kernel equations gives
$$
 B_j(g)f_i=0\quad(i\ne j),\qquad B_j(g) f_j=B g.
$$
Consequently $M_F$ maps $D\cap L(W)$ onto a space containing $W^t$, while its kernel there contains $B$. Thus
$$
 2Kr=tr< tr+1\le\dim(D\cap L(W))\le2Kr,
$$
a contradiction. The common kernel of the forms gives (1), using symmetry.

## Counting the binary points

Let $C$ be the binary points whose squares belong to $D$. Work over the algebraic closure for the ranks of evaluation maps on $C$. Choose linear coordinates $z_1,\ldots,z_t$ spanning the annihilator of $A$ (using fewer if appropriate), and complete them with $y_1,\ldots,y_{n-t}$. Property (1) shows that the evaluations of all homogeneous quadratics on $C$ are spanned by those with at least one factor $z_i$. Indeed any linear combination of the matrices $x\otimes x$ for $x\in C$ which vanishes in all such coordinates lies in $D\cap(A\otimes A)$.

Therefore in polynomial evaluations on $C$, replace each product $y_i y_j$ by a linear combination of terms with a $z$ factor. This strictly reduces the number of $y$ factors. In addition every square of a linear coordinate is the evaluation of a linear form, since the original input coordinates are binary. Applying these reductions in order of total degree and then number of $y$ factors, all polynomials reduce to linear combinations of the monomials
$$
 \prod_{i\in I}z_i,\qquad y_j\prod_{i\in I}z_i\qquad (I\subseteq\{1,\ldots,t\}).
$$
All functions on the finite binary set $C$ are polynomial, using for instance products of original coordinates and their complements. Thus $|C|\le (n-t+1)2^t$, as claimed.

The proof of (1) also works over any infinite field where the original two-sided hypothesis holds, with $t=K$ there. The counting step uses binary inputs. Applying the same argument to the span of any subset gives the hereditary cardinality estimate required for the repeated-sum argument, now with $L=2^{2K+1}$ for nonzero points.

