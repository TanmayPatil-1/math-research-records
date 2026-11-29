# A6-R Stage II — Independent Review of "Rare distances on two lines"

Reviewer: independent Stage II reviewer under protocol A6-R (GPT ruling, Nov 29 2026).
This review was produced from the pinned sources only; no prior audit, verdict, or
ruling was used. Each obligation below was re-derived independently; where a
derivation is mine rather than a paraphrase, it is written out in full.

**Sources and integrity.**
- `publication/two-lines-final.tex` — sha256 verified before review:
  `2d8ab3da16085ade899fd36836d4fb2c2844398243f48852b8c28e8dc8153ea8` (matches the
  pinned value). Not modified.
- `audit/a6r/OBLIGATIONS.md` — Stage I fixture, obligations V01–V14 with source-line
  ranges; all references below are to those V-identifiers and line ranges.
- `audit/claude-a6/SOURCES_ENR.md` — verbatim ENR Theorem 1 / eq. (2.3), p. 195.
- Own computation: `audit/a6r/stage2_recompute.py` (written for this review;
  output quoted under V04, V10, V11, V12, V14).

**External dependencies relied on (stated precisely, with hypotheses).**
- (D1) Plünnecke–Ruzsa, Petridis's form: if $A,B$ are finite nonempty subsets of an
  abelian group and $|A+B|\le K|A|$, then $|iB-jB|\le K^{i+j}|A|$ for all integers
  $i,j\ge0$. Used in V02, hence in V03, V05, V07, V09.
- (D2) ENR Theorem 1, eq. (2.3), verbatim from SOURCES_ENR.md: for $f$ strictly
  convex or concave on an interval containing a finite set $A\subset\mathbf R$,
  $|A|=n$, $S=\{(a,f(a)):a\in A\}$, and every finite $T\subset\mathbf R^2$,
  $|S+T|\ge c\min(n|T|,\,n^{3/2}|T|^{1/2})$ with an absolute constant $0<c<1$.
  Used in V03 and all overlap bounds.
- (D3) Wigert's maximal-order formula: $\max_{N\le x}\log\tau(N)
  =(\log 2+o(1))\,\dfrac{\log x}{\log\log x}$ as $x\to\infty$. Used in V06, V09, V13.
- (D4) Prime number theorem: $\theta(x)=\sum_{p\le x}\log p\sim x$ and
  $\pi(x)\sim x/\log x$; also $p_{r+1}\sim p_r$ (Bertrand's postulate
  $p_{r+1}<2p_r$ suffices for the $O(\cdot)$ uses). Used in V10.
- (D5) Chebyshev's inequality: $\Pr(|X-\mathbb E X|\ge t)\le\operatorname{Var}(X)/t^2$.
  Used in V10.

No overall verdict is given; Stage IV adjudication is separate.

---

## V01 — Global heavy-distance counting bound (tex lines 40–43)

**Verdict: VERIFIED.**

Independent derivation. A realized distance is non-rare iff its multiplicity is at
least $n+1$ (rare means multiplicity $\le n$). Distinct distances consume disjoint
sets of unordered pairs, and there are $\binom n2$ pairs in total, so if $h$ is the
number of non-rare realized distances, $h(n+1)\le\binom n2$, i.e.
$D(P)-R(P)=h\le \binom n2/(n+1)=\frac{n(n-1)}{2(n+1)}<\frac n2$ since
$\frac{n-1}{n+1}<1$. This is exactly (e:global), and it is the only input needed
wherever the manuscript converts between $D$ and $R$ up to $n/2$.

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V02 — Plünnecke–Ruzsa application (tex line 46)

**Verdict: VERIFIED.**

Independent derivation. The hypothesis in force is $|A-A|\le Km$, $|A|=m$. Apply
(D1) with ambient group $\mathbf R$, base set $A$, and summand $B=-A$; the hypothesis
of (D1) is $|A+B|=|A-A|\le Km$, satisfied. (D1) gives $|i(-A)-j(-A)|\le K^{i+j}m$
for all $i,j\ge0$. Since $i(-A)-j(-A)=jA-iA$ as sets and negation is a bijection,
$|i(-A)-j(-A)|=|iA-jA|$. Now:
- $A+A$: $i=2,j=0$ gives $|2A|=|A+A|\le K^2m$.
- $A-A$: $i=1,j=1$ gives $|A-A|\le K^2m$ (also the hypothesis).
- $A+A-A=2A-A$: $i=1,j=2$ in the form $|jA-iA|$ gives $|2A-A|\le K^3m$.
Hence each of $A+A$, $A-A$, $A+A-A$ has size $O_K(m)$, as claimed. The manuscript's
displayed inequality $|i(-A)-j(-A)|\le K^{i+j}m$ is a correct transcription of (D1)
under this substitution.

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V03 — ENR convexity estimate and uniformity (tex lines 45–55)

**Verdict: VERIFIED.**

Independent derivation. Start from (D2) verbatim: with the graph set $S$ of size
$e$ (so ENR's $n$ is $e$ here) and translating set $T=A\times A$, $|T|=m^2$:
$$
|S+T|\;\ge\;c\min\bigl(e\,|T|,\;e^{3/2}|T|^{1/2}\bigr)
\;=\;c\min\bigl(em^2,\;e^{3/2}m\bigr),
$$
where the substitution is explicit: the first term is $n|T|=e\cdot m^2$; the second
is $n^{3/2}|T|^{1/2}=e^{3/2}\cdot(m^2)^{1/2}=e^{3/2}m$. This matches the bound the
manuscript attributes to eq. (2.3) with $T=A\times A$.
The containment $S+(A\times A)\subset W_1\times W_2$ with $|W_i|\le C_Km$ gives
$|S+T|\le C_K^2m^2$. Therefore $c\min(em^2,e^{3/2}m)\le C_K^2m^2$, and I split into
the two branches of the minimum:
- Branch 1, $\min=em^2$: $cem^2\le C_K^2m^2$, so $e\le C_K^2/c=O_K(1)$.
- Branch 2, $\min=e^{3/2}m$: $ce^{3/2}m\le C_K^2m^2$, so
  $e^{3/2}\le (C_K^2/c)\,m$ and $e\le (C_K^2/c)^{2/3}m^{2/3}=O_K(m^{2/3})$.
Since $m\ge1$, the maximum of the two branch bounds is $O_K(m^{2/3})$, which is
(e:convex). Uniformity: the constant $c$ in (D2) is absolute — independent of the
graph set, the translating set, and the convex function; all $K$-dependence enters
only through $|W_i|=O_K(m)$ via (D1)/V02. Translation of either coordinate does not
change $|S+T|$ or the $W_i$ sizes, so the stated translation remark is correct.
Applicability at each later use site: the graph sets used in V05/V07/V09 are sets of
points $(s,\sqrt{s^2+h^2})$ or $(s,\sqrt{s^2+h^2-j^2})$ with $h^2>j^2$ in the second
case; $x\mapsto\sqrt{x^2+a}$ for $a>0$ has second derivative
$a/(x^2+a)^{3/2}>0$, hence is strictly convex, and the points have distinct
abscissae, so each such set is an ENR graph set $S$ over its abscissa set, as (D2)
requires.

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V04 — Arithmetic progression rigidity lemma, Lemma l:row (tex lines 59–67)

**Verdict: VERIFIED.**

Independent derivation. Let the point set have size $s\ge2$ and $d$ positive
differences; translate the left endpoint to $0$ and call the right endpoint $L$.
Project to $\mathbf R/L\mathbf Z$. The two endpoints collide at $0$ and every other
point lies in the open interval $(0,L)$, hence projects injectively; the projected
set $\bar S$ has $|\bar S|=s-1$. The map $\delta\mapsto\delta\bmod L$ is injective
on the set of positive differences (a subset of $(0,L]$: distinct elements differ
by less than $L$), and the difference $L$ maps to $0$; so the residues of positive
differences form a set $T$ with $|T|=d$ and $0\in T$. Every $\bar x\in\bar S$
($x\in(0,L)$) satisfies $\bar x\in T$ (it is the difference $x-0$) and
$-\bar x\in T$ (it is the residue of $L-x$ read backwards: precisely,
$\bar x\in -T$ since $x-L\equiv x$ and $L-x$ is a positive difference), and
$0\in T\cap(-T)$; hence $\bar S\subset T\cap(-T)$. Differences of projected points
are residues of signed differences, giving $\bar S-\bar S=T\cup(-T)$, and therefore
$$
q:=|\bar S-\bar S|=|T\cup(-T)|\le 2d-|T\cap(-T)|\le 2d-(s-1)=q_0.
$$
Now fix $x=a-b\in\bar S-\bar S$. The sets $\bar S-a$ and $\bar S-b$ are subsets of
$\bar S-\bar S$ of size $s-1$ each, so they intersect in at least $2(s-1)-q$ points;
translating by $b$ gives $|\bar S\cap(\bar S+x)|\ge2(s-1)-q$. The hypothesis
$q\le q_0<3(s-1)/2$ makes this $>(s-1)/2=|\bar S|/2$: the strict inequality is
essential and is exactly where the hypothesis is consumed. For $x,y\in\bar S-\bar
S$, the two subsets $\bar S\cap(\bar S+x)$ and $\bar S\cap(\bar S+y)$ of $\bar S$
each have size $>|\bar S|/2$, so they share an element $z$; then
$x-y=(z-y)-(z-x)\in\bar S-\bar S$. A finite subset of a group containing $0$ and
closed under $(x,y)\mapsto x-y$ is a subgroup, so $\bar S-\bar S$ is a subgroup of
$\mathbf R/L\mathbf Z$ of order $q$. The unique subgroup of order $q$ there is
$\frac Lq\mathbf Z/L\mathbf Z$ (it is the set of elements killed by $q$, and there
are exactly $q$ of them). Since $0\in\bar S$, $\bar S\subset\bar S-\bar S$, so every
original point is a multiple of $L/q$ in $[0,L]$: the set lies in the arithmetic
progression $\{0,L/q,\dots,L\}$ of $q+1\le q_0+1$ terms, with its endpoints as the
extreme terms. This is the lemma.

Independent computational check (my script, section E): all subsets of
$\{0,\dots,L\}$ containing $0$ and $L$ for $L\le16$ were enumerated; 1,136 of them
satisfy the strict hypothesis $q_0<3(s-1)/2$, and in every case the conclusion held
($|\bar S-\bar S|\le q_0$ and every point a multiple of $L/q$ modulo $L$).
Violations: 0.

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V05 — Parallel-line population and common-step rigidity (tex lines 68–76)

**Verdict: VERIFIED.**

Independent derivation, in the order the bounds are needed. Rows have coordinate
sets $A,B$, $|A|=m\ge k=|B|$, $m+k=n$, height difference $h>0$; $H$ = horizontal
lengths, $C$ = cross lengths, $E=|H\cap C|$.

*Pair counts.* A horizontal length $\ell>0$ is realized within a row of size $t$ by
at most $t-1$ pairs (pairs are determined by their left endpoint, and each point
has at most one partner at distance $\ell$ to its right); over both rows, at most
$(m-1)+(k-1)=n-2$ pairs. A cross length $\lambda$ determines its offset
$s=\sqrt{\lambda^2-h^2}\ge0$; pairs with $a-b=s$ number at most $k$ (each $b\in B$
determines $a$), and pairs with $a-b=-s$ at most $k$; total at most $2k\le n$.

*(e:parallel).* A length in exactly one of $H,C$ is rare by the pair counts
(multiplicity $\le n-2$ or $\le 2k\le n$). Hence
$R\ge|H\triangle C|=|H|+|C|-2E$. $|H|\ge m-1$ because $a_2-a_1,\dots,a_m-a_1$ are
$m-1$ distinct positive differences of $A$. $|A-B|\ge m+k-1=n-1$ (standard: for
sorted reals, $|A+(-B)|\ge|A|+|B|-1$), and $s\mapsto\sqrt{s^2+h^2}$ identifies
exactly the pairs $\{s,-s\}$, so $|C|\ge\lceil(n-1)/2\rceil\ge\lfloor n/2\rfloor$.

*The overlap $E=O(n^{2/3})$.* Assume $R\le n$; then by V01, $D\le R+n/2=O(n)$. Put
$X=A\cup B$ (coordinate union); $|X|\ge m\ge n/2$. A signed difference of two
coordinates is either $0$, $\pm$ a horizontal length, or $\pm\sqrt{\lambda^2-h^2}$
for a cross length $\lambda\in C$; hence
$|X-X|\le1+2|H|+2|C|\le1+2D=O(n)$, so $|X-X|\le K|X|$ with $K$ bounded by an
absolute constant (numerator $O(n)$, $|X|\ge n/2$). For each shared length
$d\in H\cap C$ the offset $s=\sqrt{d^2-h^2}\ge0$ is unique, and $s,d\in X-X$ by
symmetry of $X-X$. The points $(s,d)$ lie on the graph of the strictly convex
function $x\mapsto\sqrt{x^2+h^2}$ (V03). Translating by $X\times X$ sends both
coordinates into $(X-X)+X=X+X-X$, whose size is $O(|X|)$ by V02 applied to $X$.
Applying V03 with base set $X$ gives $E=O(|X|^{2/3})=O(n^{2/3})$.

*Populations.* From $R\ge|H|+|C|-2E$, $R\le n$, $|H|\ge m-1$,
$|C|\ge\lfloor n/2\rfloor$: $m\le n/2+2+2E=n/2+O(n^{2/3})$; with $m\ge n/2$ this
gives $m,k=n/2+O(n^{2/3})$, and similarly
$|H|,|C|\le n/2+O(n^{2/3})$ (each is at most $R$ minus the other's lower bound plus
$2E$).

*Row rigidity and initial segments.* Apply V04 to row $A$: its number of positive
differences is at most $|H|\le n/2+O(n^{2/3})$, so
$q_0\le2|H|-(m-1)=n/2+O(n^{2/3})<3(m-1)/2$ for large $n$; the row lies in an AP of
$q_0+1=n/2+O(n^{2/3})$ terms and has $m=n/2+O(n^{2/3})$ points, i.e. $w=O(n^{2/3})$
holes. In the index set $\{0,\dots,q\}$ with $w$ holes, for $1\le j\le q-2w$ the
$q+1-j\ge2w+1$ candidate pairs $(i,i+j)$ cannot all meet a hole (each hole spoils
at most two of them), so difference $j$ occurs. Thus $H$ contains all multiples
$j\alpha$, $1\le j\le J$, and all $j\beta$, $1\le j\le J$, where $\alpha,\beta$ are
the two row steps and $J=n/2-O(n^{2/3})$.

*Steps coincide.* If $\alpha/\beta\notin\mathbf Q$ the two segments are disjoint
($j\alpha=j'\beta$ would force rationality), giving
$|H|\ge2J=n-O(n^{2/3})$, contradicting $|H|\le n/2+O(n^{2/3})$. If
$\alpha/\beta=a/b$ in lowest terms with $a\ne b$, write $\alpha=ag$, $\beta=bg$.
One of $a,b$ is $\ge2$. If $a\ge2$: within $B$'s segment, the multiples shared with
$A$'s segment are those $j'bg$ with $a\mid bj'$, i.e. $a\mid j'$ — at most $J/a$
of them — so $|H|\ge J+J-J/a\ge 3J/2$. If $a=1$, $b\ge2$: $B$'s segment
$\{jbg:j\le J\}$ extends to index $bJ$ in units of $g$ while $A$'s segment covers
indices $\le J$; the union has at least $J+(J-J/b)\ge3J/2$ elements. Either way
$|H|\ge\frac32J-O(1)=3n/4-O(n^{2/3})$, again contradicting
$|H|\le n/2+O(n^{2/3})$ for large $n$. Hence $\alpha=\beta$.

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V06 — Half-integral offset restriction and divisor injection (tex lines 77–86)

**Verdict: VERIFIED.**

Independent derivation. Scale the common step (V05) to $1$ and translate so row
$A\subset\mathbf Z$ and row $B\subset t+\mathbf Z$ for a fixed $t\in[0,1)$. Signed
cross offsets lie in the coset $-t+\mathbf Z$; renaming $-t$ as $t$, offsets lie in
$t+\mathbf Z$. If $2t\notin\mathbf Z$, then $|\cdot|$ is injective on this coset:
$|s_1|=|s_2|$ with $s_1\ne s_2$ in $t+\mathbf Z$ forces $s_1+s_2=0$, hence
$2t\in\mathbf Z$. Injectivity gives $|C|\ge|A-B|\ge n-1$ (distinct offsets give
distinct $|s|$, hence distinct lengths $\sqrt{s^2+h^2}$), contradicting
$|C|\le n/2+O(n^{2/3})$ from V05. So $2t\in\mathbf Z$.
At an overlap $d\in H\cap C$: $d$ is a within-row difference in a step-$1$
progression, so $d\in\mathbf Z$, $d\ge1$; the offset $s\ge0$ satisfies
$s\in|t+\mathbf Z|$, so $2s\in\mathbf Z$; and $d=\sqrt{s^2+h^2}>s$ since $h>0$.
Then
$$
(2d-2s)(2d+2s)=4d^2-4s^2=4h^2=:N,
$$
and both factors are positive integers ($2d>2s$ are integers), so $N$ is a positive
integer. The horizontal diameters are $O(n)$ in these units (progressions of
$n/2+O(n^{2/3})$ terms with step $1$), so $2d+2s\le4d=O(n)$ and
$N\le(2d+2s)^2=O(n^2)$. The map $d\mapsto(2d-2s,\,2d+2s)$ is injective: from a
factor pair $(u,v)$ with $uv=N$, $u\le v$, one recovers $d=(u+v)/4$ and
$s=(v-u)/4$. The number of such pairs is the number of divisors $u$ of $N$ with
$u\le\sqrt N$, which is $\lceil\tau(N)/2\rceil\le(\tau(N)+1)/2$ (the diagonal case
$u=v$, possible only for square $N$, is the "$+1$"). Hence $2E\le\tau(N)+1$.
From (e:parallel) and $m\ge n/2$: $R\ge(m-1)+\lfloor n/2\rfloor-2E\ge n-1-2E$,
so $n-R\le1+2E\le\tau(N)+2$. If $E=0$ there is nothing to bound ($n-R\le1$), so
the assumption $E>0$ needed to define $N$ is harmless. Finally (D3) with
$x=C_0n^2$: $\log x=2\log n+O(1)$ and $\log\log x=\log\log n+o(1)$, so
$\max_{N\le C_0n^2}\tau(N)=\exp\bigl((2\log2+o(1))\frac{\log n}{\log\log n}\bigr)$,
which is (e:wigert); consequently
$\log(n-R)\le(2\log2+o(1))\frac{\log n}{\log\log n}$ for every parallel
configuration with $R\le n$, in particular for the minimizer.

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V07 — Unequal-height pins lemma, Lemma l:pins (tex lines 90–101)

**Verdict: VERIFIED.**

Independent derivation. Suppose $D\le(1+b/2)m$ (otherwise there is nothing to
prove). The row's positive differences are realized distances, so their number is
at most $D$, and $|A-A|\le2D+1=O_b(m)$; write $|A-A|\le K_bm$ with $K_b$ depending
only on $b$. There are $b+1$ lists: the row list, of size $\ge m-1$ (as in V05),
and one pin list per absolute height. A pin $(u,h)$ realizes the lengths
$\sqrt{(x-u)^2+h^2}$ for $x\in A$; these are determined by $|x-u|$, and
$x\mapsto|x-u|$ is at most two-to-one, so each pin list has size $\ge m/2$.
By the union bound, $D\ge\sum|\text{lists}|-\sum|\text{pairwise overlaps}|$, so it
suffices to bound each pairwise overlap by $O_b(m^{2/3})$; there are
$\binom{b+1}{2}=O_b(1)$ pairs.

*Row–pin overlap.* A shared length $\lambda$ satisfies
$\lambda=\sqrt{s^2+h^2}$ with $s=|x-u|$, $x\in A$, and $\lambda\in A-A$ (positive).
The map $\lambda\mapsto s=\sqrt{\lambda^2-h^2}$ is injective, so the overlap size
equals the number of graph points $(s,\lambda)$ on the strictly convex function
$\sqrt{x^2+h^2}$. Split by the sign of $x-u$ (two cases). In each case, translating
the graph points by $A\times A$: the first coordinate is $\pm(x-u)+a$, lying in a
translate of $A+A$ or $A-A$; the second is $\lambda+a'$ with $\lambda$ a signed
difference of two elements of $A$, lying in a translate of $A+A-A$. By V02 all
these sets have size $O_b(m)$. V03 with base set $A$ (whose difference set is
$O_b(m)$) bounds each case by $O_b(m^{2/3})$.

*Pin–pin overlap.* Pins $(u,h)$, $(v,j)$ with $h^2>j^2$. A shared length
$\lambda$ gives $s=|x-u|$, $t=|y-v|$ with
$\lambda^2=s^2+h^2=t^2+j^2$, i.e. $t=\sqrt{s^2+(h^2-j^2)}$; since $h^2-j^2>0$ this
is a strictly convex function of $s$ (V03). $\lambda$ determines $s$ (via
$s=\sqrt{\lambda^2-h^2}$) and then $t$, so the overlap injects into the graph
points. Split by the signs of $x-u$ and $y-v$ (four cases); after translation by
$A\times A$ each coordinate lies in a translate of $A+A$ or $A-A$, of size
$O_b(m)$ by V02. Each case contributes $O_b(m^{2/3})$ by V03.

Assembling: $D\ge(m-1)+b\cdot\frac m2-O_b(m^{2/3})
=(1+b/2)m-O_b(m^{2/3})$, as stated. Note the lemma legitimately uses one pin per
absolute height: distances from a point at signed height $\pm h$ to the row depend
only on $|h|$, and the union of the chosen $b+1$ lists is a subset of all realized
distances.

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V08 — Intersecting-line reduction to at most two off-line points (tex lines 102–104)

**Verdict: VERIFIED.**

Independent derivation. Take the larger line, with the intersection point assigned
to it; $m\ge n/2$ points on it, $k=n-m\ge1$ off it. The off-line points lie on a
line $\ell'$ meeting the row line at angle $\theta\in(0,\pi/2]$; a point at signed
arclength $\tau$ from the intersection has perpendicular distance
$|\tau|\sin\theta$ from the row line, so each positive absolute height is attained
by at most two off-line points. Assume $R\le3n/2$; by V01, $D<2n$.
If $k\ge14$, the off-line points attain at least $\lceil14/2\rceil=7$ distinct
positive absolute heights, and V07 with the fixed value $b=7$ gives
$D\ge(1+7/2)m-O(m^{2/3})=\frac92m-O(n^{2/3})\ge\frac{9n}4-O(n^{2/3})>2n$ for large
$n$ — contradiction. Hence $k\le13$.

*Heavy lengths.* Fix a length $\lambda$. Pairs involving an off-line point at this
length: pairs of two off-line points, at most $\binom k2$ in total; mixed pairs,
at most $2$ per off-line point (a circle meets the row line in at most two
points). So at most $B:=2k+\binom k2$ pairs at length $\lambda$ involve off-line
points. A heavy length (multiplicity $>n$) therefore has $>n-B\ge m-B$ pairs within
the row. For any $t$ selected positive lengths, the sum of their within-row counts
is at most $tm-\frac{t(t+1)}2$: indeed, counting pairs by their left endpoint, a
point with $i$ row points to its right contributes at most $\min(t,i)$ selected
pairs, and $\sum_{i=0}^{m-1}\min(t,i)=tm-\frac{t(t+1)}2$. If $2B$ heavy lengths
existed, selecting them would give within-row count $>2B(m-B)$, but the bound with
$t=2B$ gives $\le2Bm-B(2B+1)=2B(m-B)-B$, a contradiction (note $B\ge2$ since
$k\ge1$). Hence the number of heavy lengths is at most $2B-1=O(1)$ (recall
$k\le13$), and $D-R$, the number of non-rare lengths, is $O(1)$: $D\le R+O(1)$.

*One height, at most two points.* If two distinct positive absolute heights
occurred, V07 with $b=2$ would give $D\ge2m-O(m^{2/3})$; at this stage of the
argument $k\le13$, so $m\ge n-13$ and $2m-O(n^{2/3})=2n-O(n^{2/3})$, which exceeds
$3n/2+O(1)\ge D$ for large $n$ — contradiction. (This is the one place where the
manuscript's compression hides a real dependence: the inequality
$2m-O(n^{2/3})>3n/2+O(1)$ uses $m\ge n-13$, available because $k\le13$ was proved
first; with only $m\ge n/2$ it would fail. The order of the argument is correct.)
All off-line points thus share one absolute height, and by the at-most-two-per
height observation there are at most two of them: $k\le2$.

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V09 — Intersecting-line deficit upper bound (tex lines 106–110)

**Verdict: VERIFIED.**

Independent derivation. Continue from V08: $k\le2$, one absolute height. Let $H$
be the row's positive lengths and $C$ the lengths from one off-line pin to the
row. The row–pin overlap bound inside V07's proof applies with $b=1$: the row now
satisfies $|A-A|\le2D+1=O(m)$ because $D\le3n/2+O(1)$ and $m\ge n-2$; hence
$E=|H\cap C|=O(n^{2/3})$ by V03. Also $|H|\ge m-1$ and $|C|\ge m/2$ (V07), and
$|H|+|C|\le D+E\le3n/2+O(n^{2/3})$; using $n\le m+2$ gives
$|H|\le3n/2-m/2+O(n^{2/3})\le m+O(n^{2/3})$ and
$|C|\le3n/2-(m-1)+O(n^{2/3})\le m/2+O(n^{2/3})$.
Apply V04 to the row: $q_0=2|H|-(m-1)\le m+O(n^{2/3})<3(m-1)/2$ for large $m$, so
the row lies in an AP of $m+O(n^{2/3})$ terms; normalize the step to $1$ and
translate so the row is a subset of $\mathbf Z$. Let $u$ be the pin's horizontal
coordinate. If $2u\notin\mathbf Z$, the values $|x-u|$ for $x$ in the row are all
distinct (equality $|x_1-u|=|x_2-u|$ with $x_1\ne x_2$ integers forces
$x_1+x_2=2u\in\mathbf Z$), giving $|C|=m$, contradicting
$|C|\le m/2+O(n^{2/3})$. Hence $2u\in\mathbf Z$. At an overlap $d\in H\cap C$: $d$
is a positive integer (a row difference in $\mathbf Z$), $s=|x-u|$ has
$2s=|2x-2u|\in\mathbf Z$, and (e:factor) holds with
$N=4h^2=(2d-2s)(2d+2s)$, a positive integer with $N\le(2d+2s)^2=O(n^2)$ since
$d\le m+O(n^{2/3})=O(n)$. The V06 injection gives $2E\le\tau(N)+1$. Assemble:
$$
R\ge D-O(1)\ge|H|+|C|-E-O(1)\ge(m-1)+\tfrac m2-E-O(1)
\ge\tfrac32n-E-O(1),
$$
using $m\ge n-2$. Thus $3n/2-R\le E+O(1)\le(\tau(N)+1)/2+O(1)$, and (e:wigert)
(D3) yields $\log(3n/2-R)\le(2\log2+o(1))\frac{\log n}{\log\log n}$ for every
intersecting configuration with $R\le3n/2$, in particular the minimizer.
The closing remark also checks out: if the off-line population $k$ tends to
infinity along a sequence of configurations, the number of distinct absolute
heights is at least $k/2\to\infty$; applying V07 with any fixed $b$ (eventually
available) and then V01 gives $R\ge(1+b/2)m-n/2-o(n)\ge\frac b4n-o(n)$, and since
$b$ is arbitrary, $R/n\to\infty$.

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V10 — Prime-product selection and Chebyshev concentration (tex line 114, lines 116–122)

**Verdict: VERIFIED.**

Independent derivation. Let $L=\lfloor n/5\rfloor$ and let $M$ be the largest
product of an initial segment of the odd primes $3,5,7,\dots$ with
$M\le L^2\exp(-(\log L)^{2/3})$; $r$ = number of prime factors, $p_r$ the largest.
By (D4), $\log M=\sum_{3\le p\le p_r}\log p=\theta(p_r)-\log2\sim p_r$. Maximality
gives $\log M+\log p_{r+1}>2\log L-(\log L)^{2/3}$ where $p_{r+1}$ is the next
prime; since $p_{r+1}=O(p_r)$ (Bertrand) and $p_r\sim\log M=O(\log L)$, we have
$\log p_{r+1}=O(\log\log L)$, so
$2\log L-(\log L)^{2/3}-O(\log\log L)\le\log M\le2\log L-(\log L)^{2/3}$,
hence $\log M\sim2\log L\sim2\log n$ (as $\log L=\log n-\log5+o(1)$),
$p_r\sim\log M$, and $r=\pi(p_r)-1\sim p_r/\log p_r\sim
\frac{2\log n}{\log\log n}$ (using $\log p_r\sim\log\log n$). The shortfall of
$\log M$ below the cutoff logarithm is at most $\log p_{r+1}=O(\log\log L)$, as
stated.

$M$ is squarefree, so its $2^r$ divisors correspond bijectively to subsets of its
$r$ primes; for a uniform random divisor $U$, $\log U=\sum_{p\mid M}X_p\log p$
with $X_p$ independent Bernoulli$(1/2)$. Hence
$\mathbb E\log U=\frac12\sum\log p=\frac12\log M$ and
$\operatorname{Var}(\log U)=\sum(\log p)^2\operatorname{Var}(X_p)
=\frac14\sum_{p\mid M}(\log p)^2\le\frac14(\log p_r)(\log M)$,
bounding each $\log p$ by $\log p_r$. (I verified both moment formulas by exact
enumeration of all divisors for $p_r\in\{13,19,29\}$ in my script, section F:
computed mean and variance agree with the formulas to $<2\times10^{-15}$.)
The target interval for $\log U$ is $(\log(M/L),\log L)$; its distance from the
mean $\mu=\frac12\log M$ at either end is $\log L-\frac12\log M$, and the upper
bound $\log M\le2\log L-(\log L)^{2/3}$ gives
$\log L-\frac12\log M\ge\frac12(\log L)^{2/3}=:t$, as claimed. Now I check the
Chebyshev step with my own asymptotics rather than the manuscript's:
$\operatorname{Var}(\log U)\le\frac14\log p_r\log M
\sim\frac14(\log\log n)(2\log n)=\frac12(\log n)(\log\log n)$, while
$t^2=\frac14(\log L)^{4/3}\sim\frac14(\log n)^{4/3}$. By (D5),
$$
\Pr(|\log U-\mu|\ge t)\le\frac{\operatorname{Var}}{t^2}
\;\lesssim\;\frac{\frac12(\log n)(\log\log n)}{\frac14(\log n)^{4/3}}
=\frac{2\log\log n}{(\log n)^{1/3}}\longrightarrow0,
$$
so a $1-o(1)$ fraction of the $2^r$ divisors lie in the interval. The interval is
stable under $U\mapsto M/U$ (the endpoints are interchanged), and the involution
has no fixed point since $M$ is squarefree and $>1$, hence not a square. Pairing
each divisor with its complement therefore gives $(1-o(1))2^{r-1}$ pairs
$\{a,b\}$, $ab=M$, $a<b$; for such a pair, $b=M/a<L\iff a>M/L$ and
$a<\sqrt M\le L\exp(-\frac12(\log L)^{2/3})<L$, and $a>M/L>1$ for large $n$ (since
$\log M-\log L\sim\log L$). So all $(1-o(1))2^{r-1}$ pairs satisfy $a<b<L$, as
claimed. $M$ is odd, so $a,b$ are odd — the input V11 needs.

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V11 — Parallel construction, both parities (tex lines 123–128)

**Verdict: VERIFIED.**

Independent derivation. Let $a<b<L$, $ab=M$ be one of the V10 pairs; $a,b$ odd.
Then $d=\frac{b+a}2$ and $s=\frac{b-a}2$ are integers (odd $\pm$ odd is even),
$0<s<d<L$ ($s\ge1$ since $b-a\ge2$; $d<\frac{L+L}2=L$), and
$d^2-s^2=\frac{(b+a)^2-(b-a)^2}4=ab=M$. Distinct pairs give distinct $d$: $d$
determines $s=\sqrt{d^2-M}\ge0$, hence $\{a,b\}=\{d-s,d+s\}$.
Construction: rows $\{0,\dots,\lfloor n/2\rfloor-1\}$ and
$\{0,\dots,\lceil n/2\rceil-1\}$ at squared height $M$. Write
$A$=smaller row ($|A|=\lfloor n/2\rfloor$), $B$=larger ($|B|=\lceil n/2\rceil$),
$q=|B|-1$. Horizontal lengths are $\{1,\dots,|A|-1\}\cup\{1,\dots,|B|-1\}
=\{1,\dots,q\}$: $q$ lengths. Cross offsets $x-y$ ($x\in A$, $y\in B$) cover
$[-q,|A|-1]$, so $|x-y|$ takes every value $0,\dots,q$ and the cross lengths
$\sqrt{j^2+M}$, $j=0,\dots,q$, are $q+1$ distinct lengths. Sum of separate list
sizes: $2q+1\le n$ (equality pattern: $n$ even gives $2(n/2-1)+1=n-1$; $n$ odd
gives $2\cdot\frac{n-1}2+1=n$).
Each V10 pair produces a shared length: $d\le q$ since $d<L=\lfloor n/5\rfloor\le
q$ for large $n$, so $d$ is a horizontal length; and $\sqrt{s^2+M}=d$ with
$s\le q$, so $d$ is a cross length. Its multiplicity, computed directly:
horizontal pairs $=(|A|-d)+(|B|-d)=n-2d$ (valid since $d<|A|$);
cross pairs with $x-y=s$: $\min(|B|,|A|-s)=|A|-s$ (as $s\ge1$); with $x-y=-s$:
$\min(|B|-s,|A|)=|B|-s$ (as $|B|-s\le|A|$ because $|B|\le|A|+1$ and $s\ge1$);
total cross $=|A|+|B|-2s=n-2s$. This computation is parity-free — it covers both
parities of $n$ in one argument. Total multiplicity
$(n-2d)+(n-2s)=2n-2(d+s)=2n-2b>n$ because $d+s=b<L\le n/5<n/2$. So each shared
length is heavy, hence not rare. Therefore, with $P=(1-o(1))2^{r-1}$ pairs,
$R\le(|H|+|C|)-2P\le n-2P$ (lengths in $H\cap C$ are counted twice in the list
sum; the $P$ heavy ones contribute $0$ to $R$, and any further coincidences only
lower $R$).

Independent computational check (my script, section C), exact integer arithmetic
on squared distances, with $M=15$ (pairs $(1,15)\to d=8,s=7$ and
$(3,5)\to d=4,s=1$):
- $n=80$ (even): $|H|=39=q$, $|C|=40=q+1$; $\operatorname{mult}(8)=130
  =(80-16)+(80-14)$; $\operatorname{mult}(4)=150=(80-8)+(80-2)$; both $>80$;
  $R=75\le80-2\cdot2=76$.
- $n=81$ (odd): $|H|=40=q$, $|C|=41=q+1$; $\operatorname{mult}(8)=132
  =(81-16)+(81-14)$; $\operatorname{mult}(4)=152=(81-8)+(81-2)$; both $>81$;
  $R=77=81-2\cdot2$.
The multiplicity formula $(n-2d)+(n-2s)$ and heaviness hold for both parities,
exactly as the manuscript asserts.

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V12 — Intersecting construction (tex line 130)

**Verdict: VERIFIED.**

Independent derivation. Take $m=n-1$ points $\{0,\dots,m-1\}$ on the horizontal
axis and one pin at $\bigl(\lfloor(m-1)/2\rfloor,\sqrt M\bigr)$. Row list:
$\{1,\dots,m-1\}$, size $m-1$. Pin list: lengths $\sqrt{(x-u)^2+M}$,
$u=\lfloor(m-1)/2\rfloor$; the offsets $|x-u|$ take the values
$0,\dots,\max(u,m-1-u)=0,\dots,\lceil(m-1)/2\rceil$ (since $m-1-u=\lceil(m-1)/2
\rceil\ge u$), giving $1+\lceil(m-1)/2\rceil$ distinct lengths. Separate total
$(m-1)+1+\lceil(m-1)/2\rceil=3n/2+O(1)$ (it is $3n/2-2$ for even $n$ and
$3n/2-\frac32$ for odd $n$). Each V10 pair gives a shared length $d$: $d$ is in
the row list since $d<L\le m-1$ for large $n$, and $d=\sqrt{s^2+M}$ with
$s<d<n/5\le\lceil(m-1)/2\rceil$ for large $n$, so $d$ is in the pin list. Distinct
pairs give distinct $d$ (V11). Each shared length reduces $|H\cup C|$ by exactly
one relative to the sum of the separate lists, so with $P=(1-o(1))2^{r-1}$,
$$
R\le D\le\tfrac32n+O(1)-P,\qquad\text{i.e.}\qquad
\tfrac32n-r_\times(n)\ge(1-o(1))2^{r-1}-O(1).
$$
The support is genuinely intersecting and noncollinear: the point set is covered
by the axis and the vertical line $x=u$, which meet at the row point $(u,0)$
($u\in\{0,\dots,m-1\}$), and the pin is off the axis since $M>0$. Together with
V11's parallel bound this gives $cn-r(n)\ge(1-o(1))2^{r-1}-O(1)$ in both classes,
as stated.

Independent computational check (my script, section D), exact squared distances,
$M=15$, $n=80$ ($m=79$, $u=39$): $|H|=78=m-1$; $|C|=40=1+\lceil(m-1)/2\rceil$;
separate total $118=3n/2-2$; $|H\cap C|=2$, the shared squared lengths being
exactly $16$ ($d=4$, $s=1$) and $64$ ($d=8$, $s=7$) — precisely the two factor-pair
lengths of $M=15$, each reducing the distinct count by one: $D=116$.

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V13 — Assembly of the matching logarithmic asymptotics (tex lines 29, 31–37)

**Verdict: VERIFIED.**

Independent derivation. Upper bounds on the deficits: V06 shows every parallel
configuration with $R\le n$ has
$\log(n-R)\le(2\log2+o(1))\frac{\log n}{\log\log n}$; the parallel minimizer
satisfies $R=r_\parallel(n)\le n-2P<n$ for large $n$ by V11, so the bound applies
to it: $\log(n-r_\parallel(n))\le(2\log2+o(1))\frac{\log n}{\log\log n}$. V09
gives the same with $3n/2$ in place of $n$ for the intersecting minimizer (which
has $R\le3n/2-P+O(1)<3n/2$ by V12). Lower bounds: V11 and V12 give
$cn-r(n)\ge(1-o(1))2^{r-1}-O(1)$ for $c=1$ and $c=3/2$ respectively; since
$2^{r-1}\to\infty$ (as $r\sim\frac{2\log n}{\log\log n}\to\infty$ by V10), the
$O(1)$ is absorbed and
$\log(cn-r(n))\ge(r-1)\log2+o(1)
=(2\log2+o(1))\frac{\log n}{\log\log n}$.
The two sides agree, so
$\dfrac{\log(cn-r(n))\log\log n}{\log n}\to2\log2$ in both classes, which is
Theorem 1 (t:main). Positivity: $cn-r(n)\ge(1-o(1))2^{r-1}-O(1)\to\infty$, so
both deficits are positive (indeed unbounded) for all sufficiently large $n$, as
the theorem states. The definitions in line 29 (minima over noncollinear sets
covered by two distinct parallel lines, resp. two intersecting lines) match the
classes used throughout: the upper-bound arguments assume exactly a two-line
cover of the stated type, and the V11/V12 configurations are noncollinear members
of the respective classes (V12's support check is in V12 above).

Defect location: none. Effect on Theorem 1: n/a (verified).

---

## V14 — Finite instance and three-line construction (tex lines 134–135, 137–138)

**Verdict: VERIFIED.**

Independent recomputation (my script `audit/a6r/stage2_recompute.py`, section A;
exact integer arithmetic on squared distances; no fleet compute file was read
before this computation).

*Finite instance.* Rows $(i,0)$, $(i,\sqrt{105})$, $i=0,\dots,105$; $n=212$.
Total pairs $=\binom{212}2=22{,}366$ (script output: 22366 ✓). Factor pairs of
$105=3\cdot5\cdot7$: $(1,105),(3,35),(5,21),(7,15)$ — all factor pairs, since the
divisors of $105$ are $1,3,5,7,15,21,35,105$. They give
$(d,s)=(53,52),(19,16),(13,8),(11,4)$ via (e:construct), and indeed
$53^2-52^2=19^2-16^2=13^2-8^2=11^2-4^2=105$. My enumeration of all squared
distances finds the shared lengths (realized both horizontally and across rows)
to be exactly the squared values $\{121,169,361,2809\}$, i.e. lengths
$\{11,13,19,53\}$ — exactly four, no others. Their multiplicities, computed by
direct pair enumeration (independently: mult$(d)=2(106-d)+2(106-s)$ agrees):
$$
11\to394,\qquad 13\to382,\qquad 19\to354,\qquad 53\to214.
$$
All four exceed $212$, so all four are heavy, as claimed ("Each is heavy").
Separate list sizes: $|H|=105$, $|C|=106$ (script ✓), sum $211$; every non-shared
length is rare (horizontal lengths have multiplicity $2(106-\ell)\le210$; cross
lengths at offset $j$ have multiplicity $2(106-j)\le212$, with offset $0$ giving
$106$); hence
$R=211-2\cdot4=203$ rare distances on $212$ points — script output: distinct
distances $D=207$, rare distances $R=203$ ✓. This matches the manuscript's
"211 − 2·4 = 203" exactly.

*Three lines.* Rows $\{0,\dots,m-1\}$ at heights $0,2m,4m$; $3m$ points, rare
threshold $3m$. The three gaps give disjoint length lists: within-row lengths are
integers $\le m-1$; gap-$2m$ lengths are $\sqrt{j^2+4m^2}\ge2m>m-1$; gap-$4m$
lengths are $\sqrt{j^2+16m^2}$; and gap-$2m$ vs gap-$4m$ lists are disjoint
because $j'^2-j^2=12m^2$ has no solution with $0\le j,j'\le m-1$
($j'^2-j^2\le(m-1)^2<12m^2$). Multiplicities: within-row length $\ell$:
$3(m-\ell)\le3(m-1)<3m$, rare. Gap-$4m$ length at offset $j$: $2(m-j)\le2m$
(one row pair), rare. Gap-$2m$ length at offset $s\ge1$: two row pairs, each
contributing $2(m-s)$, total $4(m-s)$ — heavy iff $4(m-s)>3m\iff s<m/4$; at
offset $0$: $2m$, not heavy. So the heavy lengths are exactly those with
$1\le s<m/4$, numbering $\lceil m/4\rceil-1$, and the total number of distinct
distances is $(m-1)+m+m=3m-1$. Hence
$R=(3m-1)-(\lceil m/4\rceil-1)=3m-\lceil m/4\rceil$, as claimed.
My script (section B) verified this by full pair enumeration for every
$m=2,\dots,40$: computed $R$ equals $3m-\lceil m/4\rceil$ in all 39 cases.

Defect location: none. Effect on Theorem 1: n/a (verified). (The finite instance
and the three-line paragraph are remarks outside Theorem 1's proof, but both are
numerically and structurally correct as stated.)

---

## Summary of obligation verdicts

| Obligation | Verdict |
|---|---|
| V01 global bound (e:global) | VERIFIED |
| V02 Plünnecke–Ruzsa | VERIFIED |
| V03 ENR convexity estimate | VERIFIED |
| V04 Lemma l:row | VERIFIED |
| V05 parallel rigidity | VERIFIED |
| V06 divisor injection + Wigert | VERIFIED |
| V07 Lemma l:pins | VERIFIED |
| V08 intersecting reduction | VERIFIED |
| V09 intersecting deficit bound | VERIFIED |
| V10 prime product + Chebyshev | VERIFIED |
| V11 parallel construction | VERIFIED |
| V12 intersecting construction | VERIFIED |
| V13 assembly / Theorem 1 | VERIFIED |
| V14 finite instance + three lines | VERIFIED |

No GAP, ERROR, or UNRESOLVED findings. Two compressions in the manuscript were
reconstructed and found sound rather than defective: (i) V08's inequality
$2m-O(n^{2/3})>3n/2+O(1)$ depends on $k\le13$ having been proved earlier in the
same paragraph ($m\ge n-13$); (ii) V09's "$2u\in\mathbf Z$, since otherwise its
distances to all $m$ row points are distinct" is a contradiction against
$|C|\le m/2+O(n^{2/3})$, not a standalone claim. Per instructions, no overall
verdict on the manuscript is given here.
