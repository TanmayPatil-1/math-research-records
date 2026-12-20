# Local stars in induced subgraphs — Erdős #614

**LEAN-VERIFIED** · 20 December 2026 · Tanmay Patil · [Replay instructions](VERIFICATION.md) · [Lean source](LocalStars.lean)

How few edges can a simple graph on $n$ vertices have if every set of $k+2$ vertices contains a star with $k$ leaves? The leaves need not be independent. Write $f(n,k)$ for that minimum. Put $r=k+1$, $s=n-r$, $p(a)=\binom a2$ and $J=sk+p(s)$.

## Results

| Hypotheses | Conclusion | Lean declaration in `Stars614` |
|---|---|---|
| $k+2\le n\le 2k$ | $f(n,k)=J$ | `join_formula` |
| $k\ge2$, $n\ge 2k+1$ | There exists an admissible graph with $J-1$ edges | `beyond_band` |
| $k\ge57$, $2k+1\le n<5k/2$ | $f(n,k)=J-1$ | `first_correction` |
| $k\ge57$, $n=\lceil5k/2\rceil$ | $f(n,k)=J-2$ | `second_correction` |
| $k\ge32$, $k+2\le n\le 2k$ | The sharp stability statement below | `core_stability` |
| $k\ge3$, $n=2k$ | Example at the stability threshold | `core_sharp` |

Together the results determine every value from $n=k+2$ through $n=\lceil5k/2\rceil$ for $k\ge57$. For example, at $n=120$ and $k=57$ the minimum is $62\cdot57+\binom{62}2-1=5424$. With the same $k$ the minimum is $8273$ at $n=142$ and $8413$ at $n=143$. Each minimum includes both existence and a universal lower bound. The general [Erdős problem](https://www.erdosproblems.com/614) remains open.

**Sharp stability.** Suppose $k\ge32$, $k+2\le n\le2k$, and $G$ satisfies the star condition with $J+d$ edges, where $0\le d<k-2$. The entire 2-core of $H=\overline G$ has exactly $k+1$ vertices and lacks at most $d$ edges of a clique. The 2-core here means the largest induced subgraph of minimum degree at least two. Lean gives a set $U$ with that property containing every other set with the property.

The strict inequality matters. At $n=2k$, take in $H$ a clique of order $k$ and a cycle of length $k+1$ sharing just one vertex. Then $d=k-2$ and all $2k$ vertices lie in the 2-core. This shows the threshold is best possible uniformly over the range of $n$.

## Comparison with previous work

- Erdős, Reid, Schelp and Staton [formulated the underlying conjecture](https://doi.org/10.1016/0012-365X%2895%2900008-K). Only its $j=2$ case is considered here. See also [Pikhurko and Thomason](https://pikhurko.github.io/E/PikhurkoThomason02dm.pdf) and [Ma and Tang on the complement formulation](https://github.com/QuanyuTang/erdos-614-turan-reduction).
- [Caleshu](https://github.com/Caleshu/math-conjectures/blob/1400510812421322122ad247d1faa3aba450a95d/ResearchNotes/Erdos614/erdos-614-final-band.md) and [tunaovul](https://github.com/tunaovul/erdos614-certified-values/blob/main/PROOF_ALL_K.md) gave prior arguments for the first range. The latter also treats $n=2k+1$. A separate [pull request](https://github.com/Caleshu/math-conjectures/pull/2) uses Caleshu's definitions for the first range.
- [Caleshu's five-halves note](https://github.com/Caleshu/math-conjectures/blob/1400510812421322122ad247d1faa3aba450a95d/ResearchNotes/Erdos614/erdos-614-five-halves-k660.md) gives the one-edge correction and the two-edge transition for $k\ge660$, as well as an equality classification below the transition. This record lowers the sufficient threshold to 57 for the values, including the transition. The shared-vertex cycle and the three-path construction already appear in that work. This record does not formalize the classification.
- [Koch's near-diagonal theorem](https://doi.org/10.5281/zenodo.24694560) reaches $3k-1$ for $k\ge100{,}000$. See also [Koch on minimum degree two](https://doi.org/10.5281/zenodo.25134963) and [Yu's large-parameter result](https://doi.org/10.5281/zenodo.24732919). The comparisons here concern explicit hypotheses. No claim of absolute priority is made.

## Proof outline

A set is *supported* if it induces minimum degree at least two in $H$. The star condition says that no set of exactly $k+2$ vertices is supported. Since $p(n)-J=p(r)+s$, a clique on $r$ vertices with $s$ leaves attains the baseline in the complement. For $n\ge2k+1$ let the clique share a vertex with a cycle of length $k+1$ and make any spare vertices leaves. A supported set meeting the private part of the cycle must take the whole cycle. Adding just one other vertex cannot produce a supported set. This construction has $p(r)+s+1$ edges.

### How the upper bounds in the complement work

Choose a largest set $U$ containing a supported subset of each order from 4 through $u=|U|$. Write $A=V\setminus U$, $a=|A|$, $x=r-u$, $F=p(u)-e_H(U)$, $e=e_H(A)$ and $c=e_H(A,U)$. When $u\ge4$, the set $U$ itself is supported and $u\le r$. An outside vertex with two neighbors in $U$ would enlarge $U$, so $c\le a$. Call the $c$ vertices with a neighbor in $U$ attached.

A supported set in $A$ of size at most $u-3$ would enlarge $U$ by taking unions with its supported subsets. A supported set in $A$ of size from $x+1$ to $k-2$ could be completed to the forbidden size using $U$. If every nonempty set in $A$ of order at most $t$ fails to be supported, every $t$-set induces a forest. Averaging gives $te\le a(a-1)$ when $2\le t\le a$.

Two further tools handle the cases where these bounds leave little slack.

1. **Keeping attachment points.** If $F\le u-3$, choose any two or fewer vertices to keep. For any $3\le q\le u$ we can trim $U$ to $q$ vertices containing them, with minimum degree two away from the marked vertices and degree at least one at each mark. Delete an unmarked endpoint of a missing edge whenever possible. If only edges between marks are missing, choose the remaining vertices freely. A weaker assumption $F\le2u-6$ suffices to preserve minimum degree two for $q\ge9$ when $U$ starts supported. In this case the proof protects the neighbors of the vertices of degree two and both marks at each deletion.
2. **Small sets from parity.** If $e\ge a+1$, choose $a+1$ edges. Among their subsets, three distinct ones have the same degree parities on $A$, since one parity follows from the others by handshaking. Each edge occurs in at most two of their three pairwise symmetric differences. One difference therefore gives a nonempty even subgraph on at most $2(a+1)/3$ active vertices. In particular $2a\le3t$ suffices to force $e\le a$ under the forest hypothesis. With $e+c\ge a+2$ choose $a+2$ edges meeting $A$ and record all $a$ parities instead. This gives a set of at most $2(a+2)/3$ exterior vertices, each with at least two neighbors counting attachments. If $e\le a$, weight each edge by its number of ends in $A$. The total weight is at most $2a+2$, improving the size bound to $(2a+2)/3$.

For such an exterior set $T$ inducing a forest, summing the degrees gives $e_H(T)+e_H(T,U)>|T|$. Shrink it to an inclusion-minimal set $W$ with this strict inequality. Then $W$ is connected and at most two attachments suffice to preserve the inequality. Minimality forces every vertex to have degree at least two counting those attachments. Mark their endpoints in $U$ and trim to $q=k+2-|W|$ when this is in the permitted range. The union is forbidden.

### The one-edge correction

Suppose $e(H)\ge p(r)+s+2$. Then

$$
2a+6\le3u+5x,\qquad
e+c\ge a+2+F+\frac{x(2u+x-3)}2.
$$

If $u\le6$, two vertices have at most four common neighbors, since five would give a block of order seven. Counting common neighbors and using $(d-25)^2\ge0$ for each degree gives $98e(H)\le n(4n+625)$, impossible for $k\ge57$ in this range. When $u\ge7$ the exterior has no four-cycle. For $x\ge3$, use the forest bound with $t=k-2$ when $u\ge x+3$. Otherwise use the four-cycle bounds $18e\le a(a+24)$ for $u\le13$ and $34e\le a(a+80)$ for $u\ge14$. The inequalities are checked in `upper_gap`.

For $x\le2$ the exterior satisfies the forest hypothesis with $t=k-2$. While $a\le2t$ it has a vertex of degree at most three by averaging. Deleting one costs at most two units of $e-a$, or three of $e+c-a$. Using the parity bounds after up to five such deletions gives $e\le a+10$ for $x=2$, ruling that case out. For $x=1,0$ four deletions suffice for $e\le a+8$. Consequently $F\le u-3$ for $x=1$ and $F\le2u-6$ for $x=0$.

The trimming argument now excludes exterior sets of size through $k-7$ with minimum degree two counting attachments. Applying the parity argument after at most twelve deletions gives $e+c\le a+37$. This eliminates $x=1$ and gives $F\le35$ when $x=0$. Hence $U$ admits trimming down to order three and the exterior forest bound holds through $k-1$. Since $2a+2\le3(k-1)$, the ordinary parity bound gives $e\le a$. The weighted version gives a forbidden completion, proving the value.

### Why a second edge can be saved exactly at the transition

Let $n=\lceil5k/2\rceil$. Take two vertices joined by three internally disjoint paths. For $k=2j$ give all paths length $j$. For $k=2j+1$ use lengths $j,j+1,j+1$. Join one endpoint by one edge to a disjoint clique of order $k+1$. The three paths have $s$ vertices altogether and $s+1$ edges. Including the bridge gives $p(r)+s+2$ edges in the complement.

Every supported set meeting a path interior must include the whole path. The endpoint away from the bridge needs a second path, so such a set contains a cycle of order $k$ or $k+1$. Taking the third path gives more than $k+2$ vertices. If the set also meets the clique it needs at least three clique vertices, again too many. The construction therefore works.

For the converse suppose $e(H)\ge p(r)+s+3$. Applying the one-edge result after deleting each vertex forces minimum degree at least three. In the common-neighbor estimate we now keep the exact number $n(n-1)$ of ordered distinct pairs. If $u\le6$ this gives $98e(H)\le n(4n+621)$, a contradiction even at $k=57$. The adjusted exterior inequalities in `twoup_gap` force $x\le2$. The parity argument with at most six deletions gives $e\le a+12$, ruling out $x=2$ and ensuring $F\le2u-6$ in the other cases. Trimming and the parity argument with at most thirteen deletions give $e+c\le a+40$. But minimum degree three implies $3a\le2e+c\le2a+52$, impossible since $a\ge85$.

### The baseline and stability

For the baseline, the same largest-set argument uses an integer recurrence for $u\le6$. It bounds the contributions of a smaller exterior, the crossing edges and the block itself. All small inequalities are checked in Lean. For $u\ge7$ the four-cycle and forest estimates exclude $x\ge2$ under a strict violation of the claimed bound. The two remaining orders use attachment counts and trimming.

For stability one starts with $e(H)+2r\ge p(r)+n+4$. The common-neighbor count with $(d-16)^2\ge0$ and the two exterior estimates force $x\le2$. At $x=2$ at most three vertices can be unattached, yet no vertex in $A$ can have two attached neighbors. This contradicts the required edge count. At $x=1$, independence of attached vertices and the inequalities for one-vertex deletions exclude the required excess. At $x=0$ the parity and trimming arguments force $F\le u-3$. Every nonempty exterior subset now induces a forest, and each subset $T$ satisfies $e_H(T)+e_H(T,U)\le |T|$. A supported set meeting the exterior would violate that inequality. Thus $U$ is the whole 2-core, and $e(H)\le e_H(U)+s$ gives $F\le d$.

## Provenance

Tanmay Patil directed the research program, set the goal of finding Lean-verified progress on open Erdős problems and authorized publication. OpenAI Codex (GPT-6) selected this problem within that brief, developed the argument, wrote the formalization and note, and ran the local checks. The status label covers the formal statements in the source. No external review or upstream acceptance is claimed. The [archive disclosure](../../AI_USE_DISCLOSURE.md) and licenses apply to this record. Original code is MIT licensed and original prose is CC BY 4.0.
