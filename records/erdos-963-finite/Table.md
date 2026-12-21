# Exact values through 91 for Erdős problem 963

> Reading copy from [Erdos963-cores.zip](Erdos963-cores.zip). Code links to the archive refer to files inside it. Run the reproduction commands in the extracted directory.

This is a proposed extension of [OEIS A401005](https://oeis.org/A401005), the sequence for the minimum possible dissociation dimension $f(n)$ of $n$ distinct real numbers. The [OEIS source](https://github.com/oeis/oeisdata/blob/main/seq/A401/A401005.seq) checked on December 21, 2026 had terms 1 through 47. The [proposed b-file](b401005.txt) recalculates terms 1 through 91. The 44 additional terms are **5 at 48 and 49**, followed by **6 from 50 through 91**. This file does not constitute an OEIS submission or acceptance.

| Input size | $f(n)$ |
|---|---:|
| 1 | 0 |
| 2–3 | 1 |
| 4–7 | 2 |
| 8–13 | 3 |
| 14–27 | 4 |
| 28–49 | 5 |
| 50–91 | 6 |

As in [Fabian Arevalo's formulation](https://fabianarevalo.com/dissociated-subsets), write $m_k$ for the minimum size of a positive set guaranteed to contain $k$ elements with all subset sums distinct. A dissociated set contains no zero and at most one sign of any magnitude. Changing individual signs preserves dissociation by the signed-relation criterion. The positive magnitudes of $n$ distinct reals have size at least $\lfloor n/2\rfloor$. Conversely, $m$ positive elements yield $2m+1$ real elements of the same dimension by adjoining their negatives and zero. Subsets of those elements cannot increase dimension.

It therefore suffices to show
$$
(m_1,m_2,m_3,m_4,m_5,m_6)=(1,2,4,7,14,25),\qquad m_7\ge46.
$$

The first two equalities are immediate. Of $a<b<c<d$ positive, at least one of $\{a,b,c\}$ and $\{a,b,d\}$ is dissociated, since only one of the larger two can equal $a+b$. The first three positive integers show sharpness.

### Four elements

For completeness, here is a short argument using only positive reals. Suppose seven distinct positives contain no dissociated four. Inspect the elements in decreasing order, retaining each if it preserves dissociation. At least three are retained by the four-element argument, or directly because the two largest can reject at most their difference. Write the retained elements $a<b<c$.

Each rejection is the magnitude of a signed sum of previously retained elements. Before $a$ is retained only $c-b$ can be rejected. Afterwards a rejected value is smaller than $a$. Set $p=b-a,\ q=c-b$. The only possible four rejected values are
$$
p,\quad q,\quad p+q,\quad |a-q|.
$$
Indeed the other two three-term differences exceed $a$, as does the three-term sum. All four displayed values must occur and be distinct. In particular $p+q=c-a$ was rejected after $a$, so $p+q<a$. Set $t=a-q$. Then $t>p$ and $c=p+t+2q$.

Since $c>p+q+t$, dependence of $\{p,q,t,c\}$ forces one of $p,q,t$ to be the sum of the other two. Only $q=p+t$ is possible because $p<t$ and $t\ne p+q$. Now $q>p$, so $c>p+(p+q)+t$. But $p+q>p+t$ as well. Thus $\{p,t,p+q,c\}$ is dissociated, the required contradiction. The matching example is $[6]$, checked directly by [table.py](Erdos963-cores.zip).

### Five, six and seven elements

The [companion classification](Rigidity.md) gives the unique positive obstruction of size 13 for five and of size 24 for six, up to scaling. Each maximum is exact. The earlier [Lean proof for five](https://github.com/farev/Matematica/pull/2) is separate. The [Lean construction for seven](https://github.com/TanmayPatil-1/math-research-records/tree/ee1c5f4be7cceb8da1b783d1abd5c0b37176d538/records/erdos-963-seven) supplies 45 positive elements with no dissociated seven. This proves the table without assuming a value for $m_7$.

[The additional ranges](Ranges.md) are separate because values between the ranges remain undetermined here. The finite classifications are computer-assisted. Earlier threshold proposals and examples are credited in the companion note.
