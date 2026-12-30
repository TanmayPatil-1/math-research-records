# A rank bound from reducing a display to its monochromatic branches

> **Working draft · 29 December 2026.** This argument is awaiting review. See the [scope and open questions](../README.md) before using it.

Keep the notation and monomial model of [Incomplete-arms.md](Incomplete-arms.md), Section 1. No cross comparisons are mandatory. This note proves the exact formula of [Disjoint-arms.md](Disjoint-arms.md) also for **three arms without additional taxa**. More generally it gives a loss for any number of groups whose representatives are visible in common components of the outside graphs. The two-arm case with arbitrary additional taxa follows as well.

## 1. The inequality

For any subset $S$ of at least three groups, call a step $e$ in a group $i\in S$ eligible if all the other groups of $S$ belong to **one** component of $\bar G_e$. This component may include groups outside $S$. Write $a_i$ for the number of eligible steps of group $i$, zero for a singleton, and $a=\sum_{i\in S}a_i$. Then
$$
 \boxed{\displaystyle \delta\ \ge\ a-\max_{i\in S}a_i.}                  \tag{1}
$$
Here $\delta$ is the dimension of the projection of the common kernel onto all coordinates $X_e X_f$ with steps in different arms. Recall that $X_e$ is the bit difference on the endpoints of step $e$, and that the exact external count is
$$
 \sum_{i<j}m_i m_j+M(g-1)-\sum_e d_e-\delta
$$
with $g$ the total number of groups and $d_e$ the number of components of $\bar G_e$.

For three arms and no other taxa choose $S$ to be all three groups. Then each $d_e$ is either one or two, and eligibility means $d_e=1$. Therefore
$$
 \sum_e d_e+\delta\ \ge\ 2M-\max_i a_i\ \ge\ 2M-\max_i m_i
                =H(m_1,m_2,m_3).
$$
This is exactly the required bound. With two arms and at least one extra taxon, use all groups once again. Ineligible steps contribute at least two, yielding the same conclusion with the zero weights added. The one-arm and two-arm cases with fewer than three groups follow immediately from the count. The same conclusions hold with arbitrary within-arm comparisons of steps after adding their fixed-host optima. The construction attaining these bounds has complete cross comparisons, and any smaller size down to zero is attainable by taking a subfamily.

## 2. Generic weighted cuts

Work over a rational function field of characteristic two. Scalar extension leaves all binary matrix ranks unchanged. Assign two-vectors $w_i$ to the groups in $S$, generic subject to $\sum_i w_i=0$. Explicitly, the coordinates of all but one vector are independent indeterminates, and the remaining vector is their sum. Each $w_i$ is nonzero. For every partition of $S$ into three nonempty classes the sums of the vectors over the first and second classes are linearly independent. Indeed one may prescribe their sums to be the two coordinate vectors, assigning the corresponding sum to the third class.

Separately in each group $i\in S$ assign generic scalar weights $z_x$ to its taxa with total one. Use independent indeterminates except for one taxon whose weight is fixed by the sum. A specialization concentrated on any one taxon is possible. Write $z_i(U)$ for the weight of the taxa in a subset $U$ from group $i$. For each eligible step $e$ choose a scalar parameter $p_e$. Put
$$
 p_i(U)=\sum_{e\text{ eligible in }i} p_e X_e(U),\quad
 Z(U)=\sum_i w_i z_i(U),\quad P_p(U)=\sum_i w_i p_i(U).
$$
Here $X_e(U)$ is one exactly when $U$ cuts the two endpoints of $e$. Each $p_i$ is an additive weight of total zero on its arm, putting weight $p_e$ on both ends of step $e$. The assignment from step weights to taxon weights is injective by leaf elimination in the arm tree. Both two-vectors are invariant under complementation and additive on disjoint sets.

The scalar
$$
 F_p(U)=\det(Z(U),P_p(U))
       =\sum_{i,e\text{ eligible in }i} p_e X_e(U)
           \sum_{j\in S\setminus\{i\}} \det(w_j,w_i) z_j(U)
$$
is a linear functional in the monomial model, and is linear in $p$. In particular all products involve a step of one group and labels in different groups. Modulo external tests it uses **only** the coordinates between steps of different arms. To see this, expand each taxon bit in its group representative bit $Y_j$ and its internal step variables. For a fixed $e$ the coefficients $\det(w_j,w_i)$ of $X_e Y_j$ are supported in one component of $\bar G_e$ and sum to zero. Every such combination is spanned there by the edge differences $X_e(Y_j+Y_k)$, by connecting vertices to a fixed root of the component. Each edge difference is the corresponding external test modulo the first-type coordinates, as required.

## 3. What a single binary tree detects

Take a binary display tree $T$. Suppose $F_p$ vanishes on all its edge cuts. Then for **every** edge cut $U$ splitting at least two groups in $S$, all $p_i(U)$ vanish.

In fact this conclusion holds simultaneously for all such $p$, with the possible single group determined by the edge. Restrict $T$ to the taxa of groups in $S$, suppressing vertices of degree two. Each surviving split comes from an original cut, and both vectors ignore all discarded leaves. Contract every maximal pendant subtree whose leaves belong to a single group to one leaf, retaining its group and aggregate weights. These maximal subtrees are disjoint. Two distinct maximal sides of tree splits could overlap without nesting only if their union were the whole taxon set, impossible with at least three groups. Call the resulting leaves packets. There are at least three, and the reduced tree is binary.

At each trivalent vertex of the reduced tree the three incident directions admit a choice of taxa from three different groups, one in each direction. Indeed all groups occur in their union, and two directions cannot both consist entirely of the same group, by maximality of the packets. This is the three-set case of the distinct representatives condition. Now the vectors $Z$ on any two incident directions are independent. To verify that the determinant is not identically zero, specialize the weights of the three chosen groups to their chosen taxa and each remaining group to one arbitrary taxon. The three directions then give a partition of $S$ into three nonempty classes, so the assertion follows from the choice of the $w_i$.

Thus on each edge $P_p=\lambda Z$ for some scalar, by the vanishing of $F_p$ and the nonvanishing of $Z$. The three scalars at each vertex coincide, since both triples of vectors sum to zero and any two of the $Z$ vectors are independent. There is one common scalar throughout the tree. At each packet from group $i$ this gives $p_i=\lambda z_i$ on its leaf set. Summing over the packets of that group gives $0=\lambda$. Therefore the total of $p_i$ in every packet is zero. Any edge cut which is a union of packets has all $p_i(U)=0$, and a cut through a packet can split just one group. This proves the assertion.

## 4. The rank calculation

Write $K$ for the kernel in the monomial model, $\pi$ for the projection to step pairs in different arms, and $W$ for the span of the cut evaluations of one binary private tree for each external test. Put
$$
 \delta_0=\dim\pi(K\cap W),\qquad
 \omega=\operatorname{codim}\pi(W)
$$
where the codimension is in the full space of first-type coordinates. Then
$$
 \delta\ge\delta_0+\omega.
$$
Indeed $W+K$ is the whole space because the external tests evaluate on $W$ onto all their independent coordinate lines. Thus $\pi(K)+\pi(W)$ is the whole projection and $\pi(K)\cap\pi(W)$ contains $\pi(K\cap W)$.

Take the subspace $T_*$ of parameters $p$ for which $F_p$ vanishes on $K\cap W$. Its dimension $r$ is at least $a-\delta_0$, by Section 2. On any fixed private tree the values of $F_p$ on all cuts, as $p$ varies in $T_*$, have rank at most one. Each cut outside the omitted test's path intersection is in $K\cap W$, and the sum of any two cuts on that path is in $K\cap W$ as well.

Consequently the following forms on step-pair coordinates vanish on $W$, for any $p,q\in T_*$:
$$
  (p_i\otimes q_j+q_i\otimes p_j)_{i<j,\ i,j\in S}.                  \tag{2}
$$
Here $p_i,q_i$ are the coefficient vectors on the steps of the respective groups, extended by zero. To check a particular private tree, the parameters giving zero values on its cuts have codimension at most one in $T_*$. At any cut which splits more than one group, Section 3 shows that all parameters in that subspace have zero group totals there. Thus the linear map from $T_*$ to the vector of totals at that cut has rank at most one. The same rank bound is immediate for cuts splitting at most one group. All two-by-two minors vanish, which is exactly (2) on the cut.

The forms (2) span at least $r-\max a_i$ dimensions. If $r>0$, fix any nonzero $p\in T_*$ and vary $q$. When $p$ has just one nonzero group, the kernel consists only of $q$ supported in that group. When it has two or more, the kernel consists of its scalar multiples by comparing two nonzero groups and then all remaining ones. The case $r=0$ is automatic. Hence $\omega\ge r-\max a_i$. Combining the estimates gives $\delta\ge\delta_0+\omega\ge a-\max a_i$, proving (1).
