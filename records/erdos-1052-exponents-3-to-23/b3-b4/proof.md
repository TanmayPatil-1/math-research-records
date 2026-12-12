# Erdős #1052 — private reproducibility dossier

## Conditional theorem

Let \(P=25893760589\). There is no positive even unitary perfect integer \(n\) for which every odd prime whose square divides \(n\) belongs to \(\{3,5,P\}\) and
\[
v_P(n)=128,\qquad v_5(n)=4,\qquad v_3(n)\in\{3,4\}.
\]
In the earlier parametrization \(v_P(n)=128u\), this is the \(s=7,\ u=1\) branch with the exceptional repeated prime \(q\) absent. The conclusion holds for every \(I_P\), the total exponent of \(P\) supplied by the \(2\)-hub group.

## Proof

**Successor forest.** Put \(e_p=v_p(n)\), \(m=e_2\), and \(b=e_3\). A unitary divisor independently takes either \(1\) or \(p^{e_p}\) for each prime, giving \(\prod_{p\mid n}(p^{e_p}+1)=2n\). The hubs are \(2,3,5,P\). Any other prime is odd and simple. Its valuation in \(2n\) is one, so it has exactly one parent, the base of the unique successor it divides. A simple parent's odd child is at most \((p+1)/2<p\). Following parents therefore reaches a hub, and the groups of simple primes rooted at the hubs are disjoint.

**Fixed successors and the \(3\)-budget.** The \(3\)-group starts at \(28=4\cdot7\) for \(b=3\), or \(82=2\cdot41\) and \(42=2\cdot3\cdot7\) for \(b=4\), and ends at \(8=7+1\). The \(5\)-group starts at \(626=2\cdot313\) and continues through \(314=2\cdot157\), \(158=2\cdot79\), and \(80=16\cdot5\). The \(P\)-group has a fixed chain \(257,43,11\) from \(P^{128}+1=514D\), \(258=6\cdot43\), \(44=4\cdot11\), and \(12=4\cdot3\). Write \(T\) for the rest of the \(P\)-group. Each root of \(T\) divides \(D=(P^{128}+1)/514\). Such a prime has order 256 for \(P\), so it is \(1\bmod256\), distinct from the hubs, and simple. The checker excludes every candidate divisor of \(D\) through \(10^8\), including 257.

Because \(D\equiv2\bmod3\), some root is \(2\bmod3\). Its successor, together with \(258,12\) and \(42\) when \(b=4\), exhausts the \(b\) copies of \(3\). Thus this is the unique \(3\)-producing node in \(T\), its successor has valuation one at \(3\), and the node exceeds \(10^8\). Every other node of \(T\) and all simple nodes of the \(2\)-group are \(1\bmod3\).

**Why \(v_2(m)=1\) and the shared \(5\)-budget is two.** Since \(3\nmid2^m+1\), \(m\) is even. The checker proves \(\operatorname{ord}_P(2)=4852=4\cdot1213\) using primality of \(P\) and \(1213\), \(2^{2426}\equiv-1\bmod P\), and \(2^2\not\equiv-1\bmod P\). If \(P\mid2^m+1\), then \(m/2426\) is an odd integer and \(2^{2426}+1\mid2^m+1\). The checker verifies that \((2^{2426}+1)/(5P)\) is an integer congruent to \(2\bmod3\) and coprime to \(5P\). It would force a simple prime congruent to \(2\bmod3\) into the \(2\)-group, a contradiction. Thus \(P\nmid2^m+1\). Since \(2^m+1\equiv2\bmod3\) and all its simple prime divisors would be \(1\bmod3\), \(5\mid2^m+1\). The order of \(2\bmod5\) is four, so \(m\equiv2\bmod4\). The \(5\)-group supplies a second factor of \(5\) from \(80\). The simple successors of the \(2\)-group and \(T\) therefore share a budget of at most two factors of \(5\), counted with multiplicity.

**Required product.** Write \(A_2\) and \(A_T\) for the products of \((x+1)/x\) over the simple nodes of the \(2\)-group and \(T\), respectively. Dividing the unitary divisor identity by \(n\), the \(3\)- and \(5\)-group factors are \(H_3=32/27\) and \(H_5=128/125\). The fixed simple part of the \(P\)-group has factor \(F=(258/257)(44/43)(12/11)=288/257\). Therefore
\[
 A_2A_T=\frac{2}{(1+2^{-m})(1+P^{-128})H_3H_5F}
 \ge \frac{2}{(1+1/4)(1+P^{-128})H_3H_5F}.
\]

**Small packing.** Below \(B=10^7\), every node under consideration is \(1\bmod3\) and its successor cannot supply \(P\). The fixed simple primes \(7,11,43,257,313,157,79\) are unavailable. The prime \(41\) is fixed for \(b=4\) and ruled out by its \(3\)-producing successor for \(b=3\). Each small closure is determined by its top. Descend through the odd prime factors greater than five of each successor, requiring multiplicity one and disjoint child closures. The children decrease, so the sieve constructs every such closure in increasing order of top. Every possible small part is a disjoint packing. The checker finds 45, 219, and 337 closures of five costs 0, 1, and 2. It enumerates the compatible positive-cost choices, then maximizes the product of the remaining zero-cost closures with exact include-or-exclude recursion. The maximum is
\[
M_2=\frac{8112963841460668169578900514406400}{6974316037021653065238360389223007}.
\]

**Large tail.** For each large node with a large child, designate one such child. Unique parents and decreasing edges give disjoint chains ending at nodes with no large child, including direct roots that meet that description. An upward step from \(y\) to \(x\) has \(x\ge2y-1\), so \(1/x\le[B/(2B-1)]/y\). The total reciprocal sum is at most \(\lambda=(2B-1)/(B-1)\) times the sum over chain ends. An end supplying \(P\) is at least \(2P-1\), and there are at most 128 by the total \(P\)-valuation. Each remaining end with small children uses a nonempty set of small tops disjoint from every other end's set, so there are at most 601 such ends of size at least \(B\). All other ends have \(x+1=2^ad\) with \(a\ge1\) and \(d\in\{1,3,5,15,25,75\}\) by the shared budgets. If \(a_d\) is the least \(a\ge1\) for which \(2^ad-1\ge B\), the reciprocals of nodes of this form sum to at most \(2/(2^{a_d}d-1)\) for each \(d\). Thus the large reciprocal sum is bounded by
\[
s=\lambda\left(\frac{128}{2P-1}+\frac{601}{B}
+\sum_{d\in\{1,3,5,15,25,75\}}\frac{2}{2^{a_d}d-1}\right)<1.
\]
The large product is at most \(1/(1-s)\) by \(1+t\le1/(1-t)\) and \(\prod_j(1-t_j)\ge1-\sum_jt_j\) for the individual reciprocals \(t_j\). The checker bounds \(M_2/(1-s)\) above by \(1.163404832138\) and the required joint product below by \(1.176452636718\). Both are outward-rounded rational endpoints, giving the contradiction.

## Replay and exact margins

The [independent checker](audit_exact.py) uses Python 3 and NumPy for its sieve. The [saved output](audit_exact.txt) records that audit. Use the archive’s [replay entry point](../replay.sh).

Margins are the required rational lower bound minus the computed rational upper bound. The interval endpoints are exact terminating decimals from the recorded integer floors.

| Check | Certified margin interval |
|---|---|
| Joint bound, all imports | [0.013047804581, 0.013047804582) |
| \(I_P=12,\ (V_{25},Z_T,X_T)=(1,2,400)\), \(2\)-group bound | [0.282260404391, 0.282260404392) |
| \(I_P=12,\ (V_{25},Z_T,X_T)=(3,0,405)\), \(T\)-only bound | [0.342532098097, 0.342532098098) |

## Scope and upstream fit

Other \(P\)-exponents, other \(3\)- or \(5\)-exponents, exceptional repeated odd primes, and the full finiteness question remain outside the theorem's scope. The proof has a reproducible Python certificate. Lean verification and priority remain unestablished.

The current Formal Conjectures file contains the finiteness question, the parity theorem, and concrete tests, with no matching theorem slot for this conditional branch. [Formal Conjectures #1052](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean)
