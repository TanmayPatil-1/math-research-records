# Conditional exclusion for Erdős #1052

Let P=25893760589. There is no even unitary perfect n with v₃(n)=6, v₅(n)=4, v_P(n)=128 and every other odd prime divisor of exponent one. Write m=v₂(n), and use the identity ∏(p^e+1)=2n over the exact prime powers of n. In particular each simple odd prime has exactly one occurrence, with valuation one, among all the factors on the left.

## Forced imports

The factors 3⁶+1=2·5·73, 74=2·37, 38=2·19 and 20=4·5 force 73,37,19. The factors 5⁴+1=2·313, 314=2·157, 158=2·79 and 80=16·5 force 313,157,79. Finally P¹²⁸+1=514D forces 257, with 258=6·43, 44=4·11 and 12=4·3. Denote these nine simple primes by F and all remaining simple odd primes of n by R. Each member of F already has its unique incoming occurrence. The fixed factors from 3,5,P and F contribute valuations (18,2,3,0) at (2,3,5,P). Hence m≥17 and the exact remaining imports at (3,5,P), from 2ᵐ+1 and all r+1 with r∈R together, are (4,1,128). The remaining 2-adic import is m−17.

D is odd, coprime to 3·5·P and congruent to 2 modulo 3. Every prime divisor r of D satisfies ord_r(P)=256, since P¹²⁸≡−1 modulo r. Testing D modulo all integers r≡1 mod 256 with 257≤r≤10000 gives no divisor. Thus a prime divisor r≡2 mod 3 of D belongs to R above the cutoff. Its successor r+1 consumes at least one further factor of 3. Consequently the small primes in R jointly have budgets at most (3,1) at (3,5). The full large-prime bound below uses (4,1), which includes this reserved import.

Let H=∏_{r∈R}(1+1/r). The fixed unitary abundancies of the 3-chain, 5-chain and three simple primes on the 257-chain are 800/729, 128/125 and 288/257. Thus H is at least

    L = 2 / [(1+2⁻¹⁷)(1+P⁻¹²⁸)(800/729)(128/125)(288/257)].

## Small simple primes

Set B=10000. Draw p→r when p,r∈R and r divides p+1. Every edge descends, and each child has at most one parent, even when parents outside R are counted. For a possible p<B its full set of descendants including p is computed recursively by exact trial-factor data for p+1. Factors 2,3,5 are hubs; P>B. Reject a non-hub factor of exponent greater than one, a fixed or previously rejected child, two intersecting child closures, or closures exceeding the small budgets. All actual p<B pass by induction. This gives 441 possible closures and 30 terminal primes (closures with one vertex).

Label each small p by its least terminal descendant, allowing p itself. In any actual configuration all vertices with one label are on the unique ancestral path of that terminal. If their largest member is p, their set is exactly the members of p's closure with that label. For each label and import cost keep the greatest product over all such possible choices, also allowing the empty choice. Multiply across labels by a two-budget dynamic program. It may allow incompatible choices, which only enlarges the upper bound. The resulting small product is at most 607985949695016960/408326733446098807.

## Large simple primes

For each p∈R above the cutoff choose one large child if it has one. These selected edges form disjoint chains, including isolated vertices. A prime arriving directly from any hub is included in the same partition. If p→r then p≥2r−1. Thus the sum of reciprocal primes on one chain is at most (2B−1)/(B−1) times the reciprocal of its smallest member t. Classify these endpoints in the following order.

1. If P divides t+1, there are at most 128 endpoints and t≥2P−1, by the full P-import budget.
2. Of the remainder, if t has a small child, follow small descendants to a terminal. Distinct endpoints have distinct reachable terminals, by uniqueness of the incoming occurrence and because these paths consist of small vertices after the first step. Their total reciprocal contribution is at most 30/B.
3. Otherwise t+1=2ᵃ3ⁱ5ʲ with a≥1, 0≤i≤4 and 0≤j≤1. No fixed simple prime can divide t+1. For each of the ten (i,j), successive denominators 2ᵃ3ⁱ5ʲ−1 at least double as a increases, starting at a denominator ≥B. This bounds the sum by 20/B.

Therefore ∑_{r∈R,r≥B}1/r ≤ s = [(2B−1)/(B−1)]·[128/(2P−1)+50/B] < 1. The large product is at most 1/(1−s) by expanding the geometric series or by induction. Multiplying by the small bound gives H≤1.504010109734. Exact rational arithmetic gives L≥1.588198942573, a contradiction. Neither upper bound requires a factorization of D.

## Replay

From this directory run `python3 -I check.py` using the standard library, with assertions enabled. The script verifies all fixed primes by trial division, performs the bounded enumeration, and checks the strict rational comparison before printing outward-rounded values. The saved output is in `replay.txt`.
