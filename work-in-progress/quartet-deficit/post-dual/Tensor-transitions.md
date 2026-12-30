# Sparse tensor projections and changes at an active vertex

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

This note records a new tool for seeking a superlinear deficit. It is independent of the Ramsey argument in [Unrestricted-gain.md](Unrestricted-gain.md). Its conclusion controls every transition in which both tensor factors change at an active vertex. It does not yet exclude one-factor transitions or prove the superlinear bound.

## 1. Regularizing a tensor space

Over $\mathbb F_2$, let $M\subset U\otimes V$ have dimension $d$. Given $K\ge1$, choose subspaces $U_0,V_0$ maximizing
$$
 \dim(M\cap(U_0\otimes V+U\otimes V_0))-K(\dim U_0+\dim V_0).
$$
Then $\dim U_0+\dim V_0\le d/K$. The image of $M$ in $(U/U_0)\otimes(V/V_0)$, now denoted by $M$ in its new ambient factors $U,V$, satisfies
$$
 \dim M\cap(A\otimes V+U\otimes B)\le K(\dim A+\dim B) \tag{1}
$$
for every binary subspace $A\subset U,B\subset V$. Indeed lifting $A,B$ to their preimages and comparing the objectives gives precisely (1).

We will use one-sided versions, with $A$ or $B$ zero, also over the algebraic closure. These persist. For instance, maximize $\dim M\cap(U\otimes B)-K\dim B$ over the algebraic closure. This function is supermodular in $B$, since sums and intersections of the ambient $U\otimes B$ correspond to sums and intersections of the $B$. The sum of two maximizers is therefore a maximizer. The largest-dimensional maximizer is unique and invariant under the binary Frobenius automorphism. Its reduced row echelon basis is fixed under squaring, so it descends to the binary field. The same reasoning applies on the other side.

## 2. A symmetric tensor rank estimate

Let $M'\subseteq M$ be any subspace. Let $P_U(M')$ consist of tensors in $U\otimes U\otimes V$ symmetric in the first two slots, with every first-slot contraction belonging to $M'$. We have
$$
 \dim P_U(M')\le(K+1)\dim M'. \tag{2}
$$
The analogous estimate holds with $U,V$ exchanged.

Work over the algebraic closure. Choose a linear form $f$ on $U$ maximizing the rank of $f\otimes 1$ on $M'$. Write $W$ for the image and $M_1$ for the kernel. For every $g\in U^*$, $(g\otimes1)M_1\subseteq W$. Indeed in bases adapted to the kernel and image of the maximizing map, a nonzero lower-right block of the second map makes a minor of size one greater than the maximum rank nonzero to first order along $f+tg$. Thus $M_1\subseteq U\otimes W$ and $\dim M_1\le K\dim W$, yielding
$$
 \dim M_1\le\frac{K}{K+1}\dim M'.
$$
Contracting $P_U(M')$ by $f$ in the first slot costs at most $\dim M'$ dimensions, and symmetry puts its kernel in $P_U(M_1)$. Iterating proves (2).

In particular, for any collection $a_i\otimes b_i\in M'$ we can bound the span of the $a_i^{[2]}\otimes b_i$ by $(K+1)\dim M'$, where $[2]$ denotes coordinatewise squaring in fixed binary bases. Indeed $a_i\otimes a_i\otimes b_i\in P_U(M')$, and the diagonal entries in the first two slots give the required image. A further instance is essential. If also
$$
 x_i\otimes b_i+a_i\otimes y_i\in M',
$$
then
$$
 \dim \operatorname{span}\{a_i\otimes y_i\}\le(K+1)\dim M',
 \qquad
 \dim \operatorname{span}\{x_i\otimes b_i\}\le(K+1)\dim M' \tag{3}
$$
for binary vectors. In fact the tensor
$$
 (x_i\otimes a_i+a_i\otimes x_i)\otimes b_i+
           a_i\otimes a_i\otimes y_i
$$
belongs to $P_U(M')$. Taking its first-two-slot diagonal kills the first term in characteristic two. Exchange the factors for the other estimate.

## 3. A rank transfer lemma

Use finite sets of indices. For a family of vectors $u_i$ let $r_U(I)=\dim\operatorname{span}_{i\in I}u_i$, and let $r_{UX}(I)$ be the analogous dimension for $u_i\otimes x_i$. Suppose all $u_i\ne0$ and for every index subset $I$
$$
 r_{UX}(I)+r_{UY}(I)\le C r_U(I).
$$
Then
$$
 r_{XY}(I)\le C^2 r_U(I) \quad\text{for every }I. \tag{4}
$$

Here is an elementary proof. On the chosen index set let $\mathcal U,\mathcal X,\mathcal Y$ be the evaluation codes of the three vector families, the spaces of functions obtained by applying linear functionals to the vectors. The dimension of $\mathcal U\mathcal X$, the span of pointwise products, equals $r_{UX}$. Work over an infinite extension field. With $\mathcal B=\mathcal X+\mathcal Y$ choose a nonzero subspace $A\subseteq\mathcal U$ minimizing $q=\dim A\mathcal B/\dim A$, so $q\le C$.

For any other function space $\mathcal C$ one has $\dim A\mathcal B\mathcal C\le q\dim A\mathcal C$. Indeed add basis elements $c$ of $\mathcal C$ one at a time and let $A_c$ consist of $a\in A$ with $ac$ already in the previous span of $A\mathcal C$. The increase of $\dim A\mathcal C$ is $\dim A-\dim A_c$. Products from $A_c\mathcal B$ are already accounted for upon multiplication by $c$, so the increase of $\dim A\mathcal B\mathcal C$ is at most $\dim A\mathcal B-\dim A_c\mathcal B\le q(\dim A-\dim A_c)$. This proves the inequality and in particular $\dim A\mathcal B^2\le C^2\dim A$.

Take the support of $A$, where one generic member of $A$ is nonzero everywhere. On this support multiplication by that member shows that $\mathcal X\mathcal Y$ has restricted dimension at most $C^2\dim A$. On its complement the dimension of $\mathcal U$ drops by at least $\dim A$. Recurse using the hypothesis on all subsets, noting that all indices have nonzero $u_i$. This proves (4).

## 4. A bound on two-factor transitions

Suppose we have any collection of quadruples of binary vectors satisfying
$$
 a_i\ne0,\ b_i\ne0,\qquad
 a_i\otimes b_i\in M,\qquad
 x_i\otimes b_i+a_i\otimes y_i\in M.
$$
Then
$$
 \dim\operatorname{span}\{x_i\otimes y_i\}\le C(K)d \tag{5}
$$
with, for example, $C(K)=64(K+1)^{14}$.

To see this, on each index subset take $M'$ to be the span of both kinds of specified tensors. Put $a=r_A(I),b=r_B(I),t=r_{AB}(I)$. Since the base factors are nonzero, $a,b\le t\le K\min(a,b)$ by (1). Also $\dim M'\le K(a+b)$ by (1). Formula (3) gives
$$
 r_{AY}(I),\,r_{XB}(I)\le K(K+1)^2\min(a,b)=C_0\min(a,b).
$$
Apply (4) with base $A$ and other factors $B,Y$ to obtain $r_{BY}\le (K+C_0)^2a\le K(K+C_0)^2 b$. Then apply (4) with base $B$ and other factors $X,Y$. The result is
$$
 r_{XY}\le [C_0+K(K+C_0)^2]^2 b.
$$
Since $b\le d$ this gives (5), with the safe polynomial choice $C(K)=64(K+1)^{14}$.

There is a related case for three tensors of the same nonzero residue modulo $M$. Suppose their factors are
$$
 (x,y),\quad (a,b),\quad (x+a,y+b),
$$
all giving the same nonzero residue. Over $\mathbb F_4$ take $\omega^2=\omega+1$. For $u=x+\omega a$, $v=y+\omega b$, the product $u\otimes v$ lies in the scalar extension of $M$, since it is the sum of $x\otimes y+a\otimes b$ and $\omega(x\otimes y+(x+a)\otimes(y+b))$. The conjugate product is there as well. By (2) the mixed products $u^{[2]}\otimes v$ and $u\otimes v^{[2]}$ have span of dimension at most $(K+1)d$ each. Since $x,y$ are linear combinations of their respective conjugate pair of factors, the original products $x\otimes y$ in all such configurations span dimension at most $(2K+4)d$. Rank of the original binary vectors is unchanged upon scalar extension.

## 5. Interpretation

For a cross projection of a quartet kernel, after the two small factor quotients of Section 1, call an edge of a private tree active if its tensor has nonzero residue modulo $M$. These active edges form a path, being a subset of the original failure path and in fact the whole such path whenever the residue survives. At an interior point of this path the two incident active edges have the same residue. Write their factors $(x,y)$ and $(x+a,y+b)$. The third branch has factors $(a,b)$ and zero residue. Thus all lines admitting an interior transition with both factors changing have their active tensors in the $O_K(d)$-dimensional space of (5). Even in the more abstract rank-one quotient setting, junctions with three incident active edges cost just $O_K(d)$ dimensions by the $\mathbb F_4$ observation.

Consequently when $d=O(n)$, $K$ is a sufficiently large fixed constant, and both original factors have dimension proportional to $n$, there remain quadratically many independent active residues having only **one-factor changes** along their active path. The ends can still have two incident zero-residue tensors whose factors on both sides are nonzero. Further work is needed to capitalize on this reduction.

