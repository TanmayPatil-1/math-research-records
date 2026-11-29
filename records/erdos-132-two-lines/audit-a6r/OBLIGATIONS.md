# A6-R Stage I — Proof obligation extraction fixture

Manuscript: "Rare distances on two lines" (Tanmay Patil), Erdős #132 two-lines note, campaign 132-TWO-LINES.

Pinned source: `publication/two-lines-final.tex`, sha256 `2d8ab3da16085ade899fd36836d4fb2c2844398243f48852b8c28e8dc8153ea8` (157 lines).
Pinned PDF: `publication/two-lines-final.pdf`, sha256 `8ec6e27ba98e5167797becc8af90fa32acc47663506956ddb2d0c14fa34f57b5`.

Protocol: A6-R Stage I (GPT ruling, Nov 29 2026). Every excerpt below is copied character-for-character from the pinned .tex, including all LaTeX markup, and is mechanically verified in EXTRACTION_CHECK.md. Reviewers must reference obligations by their V-identifiers and these excerpts, not reconstructed quotations. This fixture extracts obligations only; it contains no audit verdict.

## Obligations

### V01

Scope: Global heavy-distance counting bound: equation (e:global), D(P)-R(P) <= binom(n,2)/(n+1) < n/2.
Source lines (two-lines-final.tex): lines 40-43.

Excerpt (lines 40-43):

```latex
Erd\H{o}s and Pach asked whether the minimum rare count over all planar sets tends to infinity \cite{problem,clemen}. Theorem~\ref{t:main} concerns two-line sets. Earlier work counts distances between points on two lines under angle hypotheses \cite{sssz}. Here multiplicities include all unordered pairs, including pairs on the same line. In either geometry we will use
\begin{equation}\label{e:global}
  D(P)-R(P)\le \binom n2/(n+1)<n/2.
\end{equation}
```

### V02

Scope: Plünnecke-Ruzsa application: |A-A| <= Km implies A+A, A-A, A+A-A are all O_K(m).
Source lines (two-lines-final.tex): line 46.

Excerpt (line 46):

```latex
Let $A\subset\RR$ have $m$ elements and $|A-A|\le Km$, for fixed $K$. Each of $A+A$, $A-A$, and $A+A-A$ has size $O_K(m)$. Indeed the Pl\"unnecke--Ruzsa inequality with base $A$ and summand $-A$ gives $|i(-A)-j(-A)|\le K^{i+j}m$ \cite{petridis}. Suppose $S$ is a set of $e$ points on the graph of a strictly convex function, with
```

### V03

Scope: ENR convexity estimate and uniformity: Elekes-Nathanson-Ruzsa Theorem 1, eq. (2.3), with translating set T = A x A, giving e = O_K(m^{2/3}); the constant is absolute, independent of the configuration.
Source lines (two-lines-final.tex): lines 45-55.

Excerpt (lines 45-55):

```latex
\paragraph{A convexity estimate.}
Let $A\subset\RR$ have $m$ elements and $|A-A|\le Km$, for fixed $K$. Each of $A+A$, $A-A$, and $A+A-A$ has size $O_K(m)$. Indeed the Pl\"unnecke--Ruzsa inequality with base $A$ and summand $-A$ gives $|i(-A)-j(-A)|\le K^{i+j}m$ \cite{petridis}. Suppose $S$ is a set of $e$ points on the graph of a strictly convex function, with
\[
                 S+(A\times A)\subset W_1\times W_2,
                 \qquad |W_1|,|W_2|=O_K(m).
\]
Theorem~1 of Elekes, Nathanson and Ruzsa \cite{enr} bounds the size of this sumset below by an absolute constant times $\min(em^2,e^{3/2}m)$. This is equation~(2.3) of that theorem, applied with the translating set $T=A\times A$: the sumset $S+(A\times A)$ above is the translate-sumset bounded there. Consequently
\begin{equation}\label{e:convex}
                       e=O_K(m^{2/3}).
\end{equation}
Translation of either coordinate has no effect on this conclusion.
```

### V04

Scope: Arithmetic progression rigidity lemma (Lemma l:row): few positive differences plus q_0 < 3(s-1)/2 force the set into an AP of at most q_0+1 terms with endpoints extreme.
Source lines (two-lines-final.tex): lines 59-67 (statement and full proof).

Excerpt (lines 59-67 (statement and full proof)):

```latex
\begin{lemma}\label{l:row}
Let a set of $s\ge2$ real points determine $d$ positive differences. Put $q_0=2d-(s-1)$. If $q_0<3(s-1)/2$, the set lies in an arithmetic progression of at most $q_0+1$ terms, with its endpoints as the extreme terms.
\end{lemma}
\begin{proof}
Translate the left endpoint to zero and write $L$ for the right endpoint. In $\RR/L\ZZ$ the projected set $S$ has size $s-1$. The $d$ positive differences have distinct residues, forming a set $T$ that contains zero. The two endpoints show $S\subset T\cap(-T)$, and $S-S=T\cup(-T)$. Therefore $q=|S-S|\le q_0$.

For $x=a-b\in S-S$, the sets $S-a$ and $S-b$ inside $S-S$ intersect in at least $2|S|-q>|S|/2$ points. Translating gives $|S\cap(S+x)|>|S|/2$. For $x,y\in S-S$, the two majority subsets of $S$ intersect, giving $x-y\in S-S$. Thus $S-S$ is a subgroup. Its $q$ elements are exactly the multiples of $L/q$ modulo $L$, since multiplication by $q$ kills it. As $0\in S$, the original set lies in the asserted progression.
\end{proof}

```

### V05

Scope: Parallel-line population and common-step rigidity: the e:parallel bounds, E = O(n^{2/3}) via e:convex, near-balanced rows m,k = n/2 + O(n^{2/3}), and coincidence of the two rows' steps.
Source lines (two-lines-final.tex): lines 68-76.

Excerpt (lines 68-76):

```latex
Give the parallel rows coordinate sets $A,B$, of sizes $m\ge k\ge1$, with $m+k=n$ and height difference $h>0$. Let $H$ be the horizontal lengths, $C$ the cross-row lengths and $E=|H\cap C|$. Every horizontal length uses at most $n-2$ horizontal pairs, by looking right from each point. Every cross length uses at most $2k\le n$ cross pairs. Hence
\begin{equation}\label{e:parallel}
R\ge |H|+|C|-2E,\qquad |H|\ge m-1,\qquad |C|\ge\lfloor n/2\rfloor.
\end{equation}
The last bound follows from $|A-B|\ge m+k-1$ (follow an increasing path in $A+(-B)$) and the at-most-two-to-one absolute value map.

We bound $n-R$ for every $P$ with $R\le n$; the construction in the final section shows the minimizer is such a $P$. For the upper bound on $n-R$ suppose $R\le n$. By \eqref{e:global}, $D=O(n)$. Set $X=A\cup B$, so $|X|\ge n/2$. All signed differences are determined up to sign by a horizontal length or by a cross length and the fixed height. Thus $|X-X|\le1+2|H|+2|C|=O(n)$. For each shared length $d$ there is a unique nonnegative cross offset $s$ with $d=\sqrt{s^2+h^2}$. Both $s$ and $d$ belong to $X-X$. Translating their graph points by $X\times X$ puts both coordinates in $X+X-X$, so \eqref{e:convex} gives $E=O(n^{2/3})$.

Now \eqref{e:parallel} gives $m,k=n/2+O(n^{2/3})$ and $|H|,|C|\le n/2+O(n^{2/3})$. By Lemma~\ref{l:row}, each row fills all but $O(n^{2/3})$ terms of a progression of length $n/2+O(n^{2/3})$. In $\{0,\dots,q\}$ with $w$ holes, every difference $1\le j\le q-2w$ occurs, since at most $2w$ of the $q+1-j$ candidate pairs meet a hole. Thus $H$ contains initial segments of $n/2+O(n^{2/3})$ positive multiples of both steps. Unequal steps give disjoint segments for an irrational ratio. For a rational ratio $a/b$ in lowest terms, one of $a,b$ is at least two, and only every $a$th or $b$th multiple in the corresponding segment can be shared. Unequal steps would give $|H|\ge3n/4-O(n^{2/3})$. For large $n$ the steps therefore coincide.
```

### V06

Scope: Half-integral offset restriction and divisor injection: 2t in Z, the factorisation (e:factor) (2d-2s)(2d+2s) = 4h^2 =: N, the injection 2E <= tau(N)+1, and the Wigert maximal-order bound (e:wigert) closing the parallel deficit.
Source lines (two-lines-final.tex): lines 77-86.

Excerpt (lines 77-86):

```latex
Scale the common step to one. Signed cross offsets lie in $t+\ZZ$ for a fixed $t$. If $2t\notin\ZZ$, absolute value is injective on this coset, giving $|C|\ge n-1$. Thus $2t\in\ZZ$. At any overlap $d$, both $2s$ and $2d$ are integers, $d>s\ge0$, and
\begin{equation}\label{e:factor}
                  (2d-2s)(2d+2s)=4h^2=:N.
\end{equation}
If $E>0$, $N$ is a positive integer of size $O(n^2)$ because the horizontal diameters are $O(n)$ in the chosen units. The factor pair determines $d$ and $s$, including the possibility of equal factors. Hence $2E\le\tau(N)+1$, where $\tau$ counts positive divisors. By \eqref{e:parallel}, $n-R\le 1+2E$. Wigert's maximal-order formula \cite{wigert} gives
\begin{equation}\label{e:wigert}
 \max_{1\le N\le C_0 n^2}\tau(N)
 =\exp\left((2\log 2+o(1))\frac{\log n}{\log\log n}\right)
\end{equation}
for each fixed $C_0>0$. This proves the desired upper bound for the parallel deficit, including the case $E=0$.
```

### V07

Scope: Unequal-height pins lemma (Lemma l:pins): m points on a line plus points at b distinct positive heights give D >= (1+b/2)m - O_b(m^{2/3}).
Source lines (two-lines-final.tex): lines 90-101 (statement and full proof).

Excerpt (lines 90-101 (statement and full proof)):

```latex
\begin{lemma}\label{l:pins}
If $m$ points lie on a line and the set has points at $b$ distinct positive perpendicular distances from it, then for fixed $b$,
\[
                    D\ge (1+b/2)m-O_b(m^{2/3}).
\]
\end{lemma}
\begin{proof}
We may suppose $D\le(1+b/2)m$. The row coordinates $A$ then have $|A-A|=O_b(m)$. Its length list has size at least $m-1$. Choose one point at each absolute height. A pin $(u,h)$ sees at least $m/2$ lengths on the row. A length shared by its list and the row list gives the graph point $(s,d)$ with $s=|x-u|$, $x\in A$, $d\in A-A$ and $d=\sqrt{s^2+h^2}$. Split by the sign of $x-u$. Translating by $A\times A$ puts the coordinates in translates of $A\pm A$ and $A+A-A$. Equation~\eqref{e:convex} bounds the overlap by $O_b(m^{2/3})$.

For two pins $(u,h),(v,j)$ with $h^2>j^2$, a shared length gives $s=|x-u|$, $t=|y-v|$ with $t=\sqrt{s^2+h^2-j^2}$. The length determines $s,t$ uniquely and is recovered from $s$. Split by both signs. Each coordinate after translation by $A$ lies in a translate of $A+A$ or $A-A$. The same convexity estimate applies. Subtract the pairwise overlaps from the sum of the $b+1$ list sizes.
\end{proof}

```

### V08

Scope: Intersecting-line reduction to at most two off-line points: k <= 13 via l:pins against e:global; the heavy-length count B = 2k + binom(k,2) forcing D <= R + O(1); two distinct heights excluded, so all off-line points share one absolute height and number at most two.
Source lines (two-lines-final.tex): lines 102-104.

Excerpt (lines 102-104):

```latex
Choose a larger line of the intersecting support, putting any intersection point on it. Write $m\ge n/2$ for its size and $k=n-m\ge1$. As in the parallel case, we bound $3n/2-R$ for every $P$ with $R\le3n/2$; the construction in the final section shows the minimizer is such a $P$. Suppose $R\le3n/2$. If $k\ge14$, the other line supplies at least seven distinct positive absolute heights, since each is attained at most twice. Lemma~\ref{l:pins} gives $D\ge(9/2)m-O(n^{2/3})$, contrary to $D<2n$ from \eqref{e:global} for large $n$. Thus $k\le13$.

At any one length at most $B=2k+\binom{k}{2}$ pairs involve the $k$ off-line points. Each heavy length (multiplicity $>n$) therefore has more than $m-B$ pairs within the large row. For $t\le m-1$ selected positive lengths, the sum of their within-row counts is at most $tm-t(t+1)/2$, by counting to the right from each row point. Applying this to $t=2B$ rules out $2B$ heavy lengths for large $m$. In particular $D\le R+O(1)$. If there were two distinct positive absolute heights, Lemma~\ref{l:pins} would give $D\ge2m-O(n^{2/3})>3n/2+O(1)$. All off-line points therefore have the same absolute height, and there are at most two of them.
```

### V09

Scope: Intersecting-line deficit upper bound: E = |H cap C| = O(n^{2/3}), row rigidity via l:row, 2u in Z, (e:factor) with N = O(n^2), and R >= 3n/2 - E - O(1) closed by (e:wigert).
Source lines (two-lines-final.tex): lines 106-110.

Excerpt (lines 106-110):

```latex
Let $H$ now be the large row's positive lengths and $C$ the lengths from one off-line pin to that row. The proof of Lemma~\ref{l:pins} gives $E=|H\cap C|=O(n^{2/3})$. Since $D\le3n/2+O(1)$, $|H|\ge m-1$, and $|C|\ge m/2$, and since now $k\le2$, so $n\le m+2$, we have $|H|\le m+O(n^{2/3})$ and $|C|\le m/2+O(n^{2/3})$. Lemma~\ref{l:row} again puts the row in a progression of $m+O(n^{2/3})$ terms. Normalize it into $\ZZ$ with unit step. The pin's horizontal coordinate $u$ has $2u\in\ZZ$, since otherwise its distances to all $m$ row points are distinct. At an overlap the integer factorization \eqref{e:factor} applies with $N=O(n^2)$. As
\[
 R\ge D-O(1)\ge |H|+|C|-E-O(1)\ge 3n/2-E-O(1),
\]
\eqref{e:wigert} gives the upper bound for the intersecting deficit as well. This proof also shows that if the smaller exclusive row population tends to infinity, then $R/n\to\infty$: use arbitrarily large fixed $b$ in Lemma~\ref{l:pins} and then apply \eqref{e:global}.
```

### V10

Scope: Prime-product selection and Chebyshev concentration: choice of M (largest initial odd-prime product below the cutoff), PNT asymptotics for log M, p_r, r; random-divisor expectation/variance and the Chebyshev conclusion giving (1-o(1))2^{r-1} pairs a<b<L with ab = M.
Source lines (two-lines-final.tex): line 114, lines 116-122.

Excerpt (line 114):

```latex
Put $L=\lfloor n/5\rfloor$. Among initial products $3,3\cdot5,3\cdot5\cdot7,\ldots$, choose the largest $M$ with $M\le L^2\exp(-(\log L)^{2/3})$. For $r$ factors and largest prime $p_r$, the prime number theorem gives $\log M\sim2\log n$, $p_r\sim\log M$ and $r\sim 2\log n/\log\log n$. Indeed $\log M=\sum_{3\le p\le p_r}\log p\sim p_r$ and $p_r=O(\log L)$. The next prime is $O(p_r)$, so the logarithm of the product falls short of the cutoff logarithm by $O(\log\log L)$.
```

Excerpt (lines 116-122):

```latex
For a uniform random divisor $U$ of $M$, each prime is selected independently with probability $1/2$. Therefore
\[
 \mathbb E\log U=\tfrac12\log M,\qquad
 \operatorname{Var}(\log U)=\tfrac14\sum_{p\mid M}(\log p)^2
 \le\tfrac14\log p_r\log M.
\]
The distance from the mean to either boundary of $(\log(M/L),\log L)$ is at least $\tfrac12(\log L)^{2/3}$. Chebyshev's inequality puts a $1-o(1)$ fraction of divisors inside. Pairing each with its complement gives $(1-o(1))2^{r-1}$ distinct pairs $a<b<L$ with $ab=M$. The product is squarefree and exceeds one. Both factors are odd, so
```

### V11

Scope: Parallel construction, including both parities: (e:construct) d = (b+a)/2, s = (b-a)/2 integral with d^2 - s^2 = M; aligned intervals of sizes floor(n/2) and ceil(n/2) at squared height M; shared length multiplicity (n-2d)+(n-2s) > n for both parities.
Source lines (two-lines-final.tex): lines 123-128.

Excerpt (lines 123-128):

```latex
\begin{equation}\label{e:construct}
             d=(b+a)/2,\qquad s=(b-a)/2
\end{equation}
are integers with $0<s<d<L$ and $d^2-s^2=M$. Distinct pairs give distinct $d$, since $s\ge0$ is determined by $d$ and $M$.

For parallel lines use aligned integer intervals of sizes $\lfloor n/2\rfloor$ and $\lceil n/2\rceil$, each starting at zero, with squared height $M$. Writing $q=\lceil n/2\rceil-1$, the separate lists have $q$ horizontal lengths and $q+1$ cross lengths, indexed by offsets $0,\ldots,q$. Each pair in \eqref{e:construct} produces a shared length. Its multiplicity is $(n-2d)+(n-2s)>n$, since $d+s=b<L$. The two summands count horizontal pairs and cross pairs of positive offset, respectively, for both parities of $n$. Each such length thus reduces the rare count by two from the sum of the separate list sizes, which is at most $n$.
```

### V12

Scope: Intersecting construction: m = n-1 consecutive integer points plus one point at height sqrt(M); separate lists total 3n/2 + O(1); each factor pair produces a shared length.
Source lines (two-lines-final.tex): line 130.

Excerpt (line 130):

```latex
For intersecting lines use $m=n-1$ consecutive integer points on the horizontal axis and one point at height $\sqrt M$ above $\lfloor(m-1)/2\rfloor$. The separate row and pin lists have $(m-1)+(1+\lceil(m-1)/2\rceil)=3n/2+O(1)$ lengths in all. Each pair in \eqref{e:construct} produces a shared length, reducing even the distinct-distance count by one. The off-line point and its perpendicular foot specify an intersecting support. These examples give $cn-r(n)\ge (1-o(1))2^{r-1}-O(1)$ in both classes. Together with \eqref{e:wigert} this proves Theorem~\ref{t:main}. \hfill$\square$
```

### V13

Scope: Assembly of matching logarithmic asymptotics: Theorem 1 (t:main) — the deficit upper bounds (V06, V09, via e:wigert) match the construction lower bounds (V11, V12) at log(cn - r(n)) log log n / log n = 2 log 2, for c = 1 (parallel) and c = 3/2 (intersecting).
Source lines (two-lines-final.tex): line 29 (definitions of R, D, r_parallel, r_times), lines 31-37 (Theorem 1 statement).

Excerpt (line 29 (definitions of R, D, r_parallel, r_times)):

```latex
Write $R(P)$ for the number of realized rare distances and $D(P)$ for the number of realized positive distances. For $n\ge3$, let $r_\parallel(n)$ and $r_\times(n)$ minimize $R(P)$ over \emph{noncollinear} $n$-point sets covered by two distinct parallel lines and two intersecting lines, respectively. The second class includes perpendicular lines. Each minimum is taken over its own class.
```

Excerpt (lines 31-37 (Theorem 1 statement)):

```latex
\begin{theorem}\label{t:main}
For $r=r_\parallel$ with $c=1$, and for $r=r_\times$ with $c=3/2$, one has
\[
  \lim_{n\to\infty}
  \frac{\log(cn-r(n))\,\log\log n}{\log n}=2\log 2.
\]
Both deficits are positive for all sufficiently large $n$.
```

### V14

Scope: Finite instance and three-line construction: 106+106 aligned unit-spaced rows at squared height 105, factor pairs (1,105), (3,35), (5,21), (7,15) giving shared lengths 53, 19, 13, 11, all heavy, 203 rare distances on 212 points; three aligned rows at heights 0, 2m, 4m giving R = 3m - ceil(m/4).
Source lines (two-lines-final.tex): lines 134-135 (finite instance), lines 137-138 (three lines).

Excerpt (lines 134-135 (finite instance)):

```latex
\paragraph{A finite instance.}
Take $106$ points on each of two aligned unit-spaced rows and let the squared height be $105$. Its four positive factor pairs are $(1,105)$, $(3,35)$, $(5,21)$ and $(7,15)$. They give exactly the four shared lengths $53,19,13,11$. Each is heavy. The separate list sizes are $105$ and $106$, giving $211-2\cdot4=203$ rare distances on $212$ points.
```

Excerpt (lines 137-138 (three lines)):

```latex
\paragraph{What changes on three lines.}
With $m$ consecutive unit-spaced points on each of three aligned rows at heights $0,2m,4m$, the three vertical gaps $0,2m,4m$ give disjoint lists of lengths. Only the middle gap can be heavy. At positive offset $s$ its multiplicity is $4(m-s)$, exceeding $3m$ exactly when $s<m/4$. The zero offset has multiplicity $2m$. Thus $R=3m-\lceil m/4\rceil$. Determining the best leading constant for three equally spaced supporting lines remains a separate extremal question.
```

## Dependencies — external results invoked by the manuscript

### ENR Theorem 1 (Elekes-Nathanson-Ruzsa, Convexity and sumsets) — the convexity lower bound on |S + (A x A)|, eq. (2.3); load-bearing for V03 and every O(m^{2/3}) overlap bound.

Excerpt (invocation, line 51):

```latex
Theorem~1 of Elekes, Nathanson and Ruzsa \cite{enr} bounds the size of this sumset below by an absolute constant times $\min(em^2,e^{3/2}m)$. This is equation~(2.3) of that theorem, applied with the translating set $T=A\times A$: the sumset $S+(A\times A)$ above is the translate-sumset bounded there. Consequently
```

Excerpt (bibliography entry, line 151):

```latex
\bibitem{enr} G. Elekes, M. B. Nathanson and I. Z. Ruzsa, \href{https://doi.org/10.1006/jnth.1999.2386}{Convexity and sumsets}, J. Number Theory 83 (2000), 194--201, Theorem 1, eq.~(2.3), p.~195.
```

### Plünnecke-Ruzsa inequality, via Petridis's proof — bounds on iterated sum/difference sets of A; load-bearing for V02 and the O_K(m) size of W_1, W_2 in V03.

Excerpt (invocation, line 46):

```latex
Let $A\subset\RR$ have $m$ elements and $|A-A|\le Km$, for fixed $K$. Each of $A+A$, $A-A$, and $A+A-A$ has size $O_K(m)$. Indeed the Pl\"unnecke--Ruzsa inequality with base $A$ and summand $-A$ gives $|i(-A)-j(-A)|\le K^{i+j}m$ \cite{petridis}. Suppose $S$ is a set of $e$ points on the graph of a strictly convex function, with
```

Excerpt (bibliography entry, line 150):

```latex
\bibitem{petridis} G. Petridis, \href{https://arxiv.org/abs/1101.3507}{New proofs of Pl\"unnecke-type estimates for product sets in groups}, Combinatorica 32 (2012), 721--733.
```

### Wigert's maximal-order formula for the divisor function tau(N) — load-bearing for V06, V09 and the assembly V13; the manuscript also cites the Elsholtz-Technau-Technau statement of the same formula.

Excerpt (invocation, line 81):

```latex
If $E>0$, $N$ is a positive integer of size $O(n^2)$ because the horizontal diameters are $O(n)$ in the chosen units. The factor pair determines $d$ and $s$, including the possibility of equal factors. Hence $2E\le\tau(N)+1$, where $\tau$ counts positive divisors. By \eqref{e:parallel}, $n-R\le 1+2E$. Wigert's maximal-order formula \cite{wigert} gives
```

Excerpt (bibliography entry, line 152):

```latex
\bibitem{wigert} S. Wigert, Sur l'ordre de grandeur du nombre des diviseurs d'un entier, Ark. Mat. Astr. Fys. 3 (1907), no. 18. The maximal-order formula is also stated in \href{https://arxiv.org/abs/1709.04799}{C. Elsholtz, M. Technau and N. Technau (2019)}.
```

### Prime number theorem — used for log M ~ 2 log n, p_r ~ log M, r ~ 2 log n / log log n in V10; invoked by name, no separate citation.

Excerpt (invocation, line 114):

```latex
Put $L=\lfloor n/5\rfloor$. Among initial products $3,3\cdot5,3\cdot5\cdot7,\ldots$, choose the largest $M$ with $M\le L^2\exp(-(\log L)^{2/3})$. For $r$ factors and largest prime $p_r$, the prime number theorem gives $\log M\sim2\log n$, $p_r\sim\log M$ and $r\sim 2\log n/\log\log n$. Indeed $\log M=\sum_{3\le p\le p_r}\log p\sim p_r$ and $p_r=O(\log L)$. The next prime is $O(p_r)$, so the logarithm of the product falls short of the cutoff logarithm by $O(\log\log L)$.
```

### Chebyshev's inequality — used for the divisor concentration in V10; invoked by name, no separate citation.

Excerpt (invocation, line 122):

```latex
The distance from the mean to either boundary of $(\log(M/L),\log L)$ is at least $\tfrac12(\log L)^{2/3}$. Chebyshev's inequality puts a $1-o(1)$ fraction of divisors inside. Pairing each with its complement gives $(1-o(1))2^{r-1}$ distinct pairs $a<b<L$ with $ab=M$. The product is squarefree and exceeds one. Both factors are odd, so
```

### begcdn public research note (heavy-line.md) — the comparison of pins at unequal heights appears in prior public work; acknowledged in the Scope and priority paragraph (relevant to V07/V08 priority, not to validity).

Excerpt (scope paragraph, line 141):

```latex
The rigidity argument uses the convex sumset and divisor estimates cited above. The comparison of pins at unequal heights appears in prior public work \cite{begcdn}. Factor-pair constructions for almost-collinear integral point sets appear in Kurz and Wassermann and in Solymosi \cite{kw,sol}. Here those pairs count shared distances in full rows after the rigidity step has forced a lattice scale. A restricted-case theorem here does not settle the two assertions of Problem~132 for unrestricted planar sets.
```

Excerpt (bibliography entry, line 153):

```latex
\bibitem{begcdn} @begcdn, \href{https://gist.github.com/begcdn/9d76070ab5a797bd8d3dc290bc962756/5062de00f2c867642752e272b940ae2b9bd7542e}{Rare distances forced by a line containing many points}, public research note, file \texttt{heavy-line.md}, revision pinned at the link, accessed 29 November 2026.
```

### Kurz-Wassermann Lemma 2 and Solymosi (2026), Section 5 — factor-pair constructions for almost-collinear integral point sets appear in prior work; acknowledged in the Scope and priority paragraph (relevant to V10-V12 priority, not to validity).

Excerpt (scope paragraph, line 141):

```latex
The rigidity argument uses the convex sumset and divisor estimates cited above. The comparison of pins at unequal heights appears in prior public work \cite{begcdn}. Factor-pair constructions for almost-collinear integral point sets appear in Kurz and Wassermann and in Solymosi \cite{kw,sol}. Here those pairs count shared distances in full rows after the rigidity step has forced a lattice scale. A restricted-case theorem here does not settle the two assertions of Problem~132 for unrestricted planar sets.
```

Excerpt (bibliography entries, lines 154-155):

```latex
\bibitem{kw} S. Kurz and A. Wassermann, \href{https://arxiv.org/abs/0804.1307}{On the minimum diameter of plane integral point sets}, Lemma 2.
\bibitem{sol} J. Solymosi, \href{https://arxiv.org/abs/2606.26311}{Distances in planar integral point sets}, preprint (2026), arXiv:2606.26311, Section 5.
```

### Contextual citations (not load-bearing for Theorem 1): Erdos-Pach Problem 132 statement (Bloom ed.; Clemen-Dumitrescu-Liu) and Sharir-Sheffer-Solymosi on distinct distances on two lines.

Excerpt (invocation, line 40):

```latex
Erd\H{o}s and Pach asked whether the minimum rare count over all planar sets tends to infinity \cite{problem,clemen}. Theorem~\ref{t:main} concerns two-line sets. Earlier work counts distances between points on two lines under angle hypotheses \cite{sssz}. Here multiplicities include all unordered pairs, including pairs on the same line. In either geometry we will use
```

Excerpt (bibliography entries, lines 147-149):

```latex
\bibitem{problem} T. F. Bloom (ed.), \href{https://www.erdosproblems.com/132}{Erd\H{o}s Problem 132}.
\bibitem{clemen} F. C. Clemen, A. Dumitrescu and D. Liu, \href{https://doi.org/10.1007/s10474-025-01562-y}{On multiplicities of interpoint distances}, Acta Math. Hungar. 177 (2025), 231--245.
\bibitem{sssz} M. Sharir, A. Sheffer and J. Solymosi, \href{https://www.math.tau.ac.il/~michas/do2l.pdf}{Distinct distances on two lines}, J. Combin. Theory Ser. A 120 (2013), 1732--1736.
```
