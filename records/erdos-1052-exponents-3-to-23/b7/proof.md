# Conditional Erdős #1052 exclusion for v₃(n)=7

Set P=25893760589. There is no even unitary perfect n with v₃(n)=7, v₅(n)=4, v_P(n)=128 and all other odd prime exponents equal to one.

Write m=v₂(n). Unitary perfection gives ∏(p^e+1)=2n over the exact prime powers of n. Each simple odd prime therefore receives exactly one factor of itself from exactly one source. The forced factorizations are
```
3^7+1 = 4·547, 548 = 4·137, 138 = 6·23, 24 = 8·3
5^4+1 = 2·313, 314 = 2·157, 158 = 2·79, 80 = 16·5
P^128+1 = 514D, 258 = 6·43, 44 = 4·11, 12 = 4·3
```
These require nine distinct simple primes, forming the fixed set F. Let R be the other simple odd primes of n. The sources 3^7, 5^4, P^128 and F supply valuations (21,4,1,0) at (2,3,5,P). In particular m≥20. The remaining sources 2^m and R have exact imports (m−20,3,3,128). A member of F cannot divide any successor r+1 for r in R, since its incoming factor is already assigned.

Here D is odd and D≡2 mod 3, so it has some prime divisor r≡2 mod 3. Every prime divisor of D has order 256 for P, as P^128≡−1 and the order divides 256. The checker verifies that D is indivisible by any integer congruent to 1 modulo 256 between 257 and B=10000. Thus r belongs to R above B and its successor spends at least one factor of 3. The small primes in R consequently have joint capacities (2,3) at (3,5).

For H=∏_{r∈R}(1+1/r), the unitary identity and m≥20 give
```
H ≥ L = 2 / [(1+2^−20)(1+P^−128)(256/243)(128/125)(288/257)].
```
The last three ratios are the unitary abundancies of 3^7 with its three simple successors, 5^4 with its three simple successors, and the three simple primes on the 257 chain.

For the small part, draw a dependency edge p→q whenever p,q∈R and q divides p+1. Edges descend, and each prime has at most one parent. Every possible p<B is tested in increasing order by removing the 2,3,5 parts from p+1, then joining the known full closures of its other prime factors. Repeated factors, unavailable children and intersecting closures are forbidden by unique incoming factors. The closure must fit the small capacities. Every actual small prime passes by induction. A terminal is a prime whose full closure consists of itself. Label each small prime by its least terminal descendant. All actual vertices of a given label lie on a single ancestral path to that terminal. From the largest p of that label, every vertex on this path has the same label, since a smaller terminal descendant anywhere on it would also be a descendant of p. Thus the contribution for this label is exactly the part of p's full closure bearing that label. The checker keeps a maximum over these choices at each cost, including the empty choice, and combines labels with a two-budget dynamic program. Dropping compatibility between choices gives an upper bound. The enumeration gives 484 closures, 35 terminal labels, and a small product at most 4701758010974797824000/3003389657503245259849.

For the large part, choose one large child of each prime having any. The chosen edges form disjoint chains containing every large prime, including direct imports from hubs. For edge p→q, p≥2q−1. With endpoint t≥B and j steps upward, p≥2^j(t−1)+1, so 1/p≤[t/(t−1)]2^−j/t. More sharply p≥(2−1/B)^j t, giving total chain reciprocal sum ≤[(2B−1)/(B−1)]/t. Bound the endpoint reciprocal sum by classifying endpoints in this order.

1. If P divides t+1, at most 128 endpoints can occur and each t≥2P−1.
2. Otherwise if t has a small child, charge it to a reachable small terminal. Two endpoints cannot share a terminal, since its unique ancestral path reaches at most one large vertex with only small vertices below it. This costs at most 35/B.
3. Otherwise t+1=2^a3^i5^j with 0≤i,j≤3. For each coefficient 3^i5^j the candidate denominators t≥B at least double along increasing a, so the sum costs at most 2/B per coefficient, for a total of 32/B.

The resulting total reciprocal bound is S=9913119173140163/739747748926890000<1. The large product is at most 1/(1−S), since multiplying geometric series in the individual reciprocals gives a coefficientwise lower bound on the geometric series in their sum. Hence H≤1.586747337693 while L≥1.654384942641. The exact rational gap is greater than 0.067637604948.

Run `node check.cjs` in this directory. The standalone checker uses exact integer and rational arithmetic and trial division in the stated finite ranges.
