# Conditional Erdős #1052 exclusions for b=11, 13, 23

Let n be even and unitary perfect, P=25893760589, v₅(n)=4, v_P(n)=128, and every other odd exponent apart from b=v₃(n) equal to one. Under these hypotheses each of b=11,13,23 is impossible.

Write m=v₂(n). The identity ∏(p^e+1)=2n over exact prime powers p^e of n forces every simple odd prime to occur exactly once among all source factors, with valuation one. The common forced successors are 313→157→79 from 5⁴+1=626 and 257→43→11 from P¹²⁸+1=514D. These two groups, including both hub factors, import (13,2,1,0) at (2,3,5,P). The calculation of imports from the P factor uses its known divisor 514 and D coprime to 2·3·5·P.

For b=23, 3²³+1=4·23535794707. The latter prime's successor is 4·79·74480363. Meanwhile 157+1=2·79. Both sources are forced, and v₇₉(2n)=1, a contradiction. The collision occurs before a consistent fixed valuation budget can be formed.

For b=11, 3¹¹+1=4·67·661 gives 67→17 and 661→331→83→7. These sources including 3¹¹ import (13,3,0,0). For b=13, 3¹³+1=4·398581, with 398582=2·17·19·617 and 617→103→13→7. These sources including 3¹³ import (14,3,1,0). All exact source factorizations and prime certifications by trial division are in the checker and trace. The aggregate fixed imports are (26,5,1,0) and (27,5,2,0), respectively. Thus m≥25 and m≥26, respectively. After the fixed sources, the imports at (3,5,P) from the remaining simple primes and 2ᵐ together must be (6,3,128) and (8,2,128).

## Rational product comparison

Let F be the fixed simple primes and R be all other simple odd primes in the hypothesized n. Let H=∏_{r∈R}(1+1/r). Its required lower bound L is 2 divided by the product of the exact abundancies of the fixed prime powers and 1+2⁻ᵐ⁰, with m₀ the proved lower bound on m.

Since D≡2 modulo 3, some prime divisor r of D is 2 modulo 3. The order of P modulo any prime divisor of D is 256, since P¹²⁸≡−1 and P²⁵⁶≡1. Trial division through B=10,000 in the progression 1 modulo 256 shows r>B. The incoming occurrence of every member of F is already assigned, so r belongs to R in any hypothetical solution. Its successor spends at least one factor of 3 above the cutoff. Hence small primes in R jointly fit budgets (5,3) and (7,2), respectively.

Connect p→q when p,q∈R and q divides p+1. Edges descend and every child has at most one parent. For each prime p<B, compute its entire candidate closure by adjoining the already computed closures from the non-hub prime divisors of p+1. Reject a fixed prime, an unavailable child, a repeated simple factor, any intersecting child closures, or costs above the small budgets. Every actual small prime passes inductively. A terminal is a vertex with no children. Label each prime by its least terminal descendant, allowing itself. Any actual vertices with one label lie on the unique ancestral path to the terminal. Their entire contribution is the part of the largest such prime's closure carrying that label. A two-budget dynamic program multiplies the maximum choices across distinct labels, including empty choices. Omitting cross-label compatibility can only increase the bound. The checker finds 420 closures and 49 labels for b=11, and 310 closures and 45 labels for b=13.

For the large primes, choose one large child from each vertex having any. These edges partition all large vertices into disjoint chains. A direct import from a hub is also included as a vertex if large. Each edge p→q has p≥2q−1≥(2−1/B)q. Thus each chain contributes at most (2B−1)/(B−1) times the reciprocal of its smallest vertex t to the reciprocal sum. For endpoints with P dividing t+1 there are at most 128 endpoints, each t≥2P−1. Of the rest, those with a small child can be charged to distinct small terminals by following small children, since each child has a unique parent and the path after the first step stays below B. Each costs at most 1/B. All remaining endpoints have t+1=2ᵃ3ⁱ5ʲ, with i and j bounded by the full remaining budgets h₃ and h₅. For each (i,j), the eligible denominators at least double along increasing a, so their reciprocal sum is at most 2/B. This gives
```
S = (2B−1)/(B−1) × [128/(2P−1) + (terminal count + 2(h₃+1)(h₅+1))/B].
```
Each S is smaller than one. The large product is at most 1/(1−S), by comparing the expanded product with the geometric series in the sum of the reciprocals. With U the small-product bound times 1/(1−S), exact rational comparisons give the following outward-rounded intervals.

| b | H≤U, rounded up | H≥L, rounded down | L−U, rounded down |
|---|---:|---:|---:|
| 11 | 1.348570566689 | 1.395888584974 | 0.047318018286 |
| 13 | 1.253573509276 | 1.256299745197 | 0.002726235921 |

Run `python3 -I check.py` from this directory under standard Python with assertions enabled. The saved output is in replay.txt.
