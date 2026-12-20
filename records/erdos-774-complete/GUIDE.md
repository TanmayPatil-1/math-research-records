# How the selection and counting proofs fit together

[Complete source](Proof774.lean) · [Verification and prior work](README.md)

A finite set is dissociated if its subsets have distinct sums. A collision is a pair of distinct subsets with the same sum. Delete their common elements. The two residual sets are disjoint, have equal sums and contain at least one element between them. We call this a signed relation.

The hypothesis says that every finite sample has a dissociated subset of relative size at least $\delta$, with the same $\delta>0$ for all samples. Repeated extraction alone might take a number of rounds growing with the sample. The argument needs a single palette that works at every size.

## 1. A primary group for each collision

Start with [`DissLift.partition`](Proof774.lean#L196). The counting theorem fixes an integer $s\ge 8$ as a function of $\delta$. Write $b=s^4$. A vertex receives a level and a word of $b$ bits. Its final color is the pair consisting of its level modulo $b$ and its word.

Suppose that a monochromatic signed relation survives. Write $m_j$ for its number of vertices at level $j$. Choose a primary level $h$ maximizing $m_j/2^j$. Its group is nonempty. The other levels satisfy $m_j 2^h\le m_h 2^j$, and any occupied level is congruent to $h$ modulo $b$. We seek labels that prevent the primary group of every such relation from having a common word.

At a fixed level, the sets available for the relation form a profile. Enlarging any of these sets can only increase the possible groups. The argument splits here.

* H2 bounds the fraction of bad words when a profile is fixed.
* H1 selects levels and words simultaneously, using only monotonicity, containment of groups in the primary available set and the fixed-profile estimate.

## 2. What a bad word reveals

See [`DissPart.recover`](Proof774.lean#L1022) and [`DissPart.complete_count`](Proof774.lean#L1347). A bad word admits a list of relations with many primary vertices appearing exactly once, bounded total primary volume and bounded total bit error. Keep one such list per bad word. Record the counts indexed by level, vertex, sign and proposed common word. At the primary level store the bitwise difference from the actual word at the vertex.

This record determines the singleton vertices. Choose a large dissociated subset of them. If two assignments have the same record and agree outside that subset, add up the signed equations separately for each proposed word. Terms outside the subset cancel between the two lists. On the subset, each vertex appears once, with a known sign. Moving terms to opposite sides produces equal subset sums, forcing the same vertices on both sides. This recovers the proposed word at each singleton, hence its actual word. The proof never needs to recover how terms were grouped into individual equations.

The number of records is controlled by giving each count a base cost and an additional cost per occurrence. On the primary level, the cost increases with the number of differing bits. Far below the primary level there are potentially many vertices but few occurrences. Far above it the roles reverse. The two prices can therefore be interchanged. The level gaps and the bound on $m_j$ make the resulting cost estimates summable. The Kraft inequalities in the code then bound the fraction of bad assignments by $1/4$.

## 3. Why a single profile estimate is enough

For a sample $F$, give level $j$ the budget $M_j=|F|/4^j$. Stop when it first falls below $1/2$. An input vector at level $j$ has nonnegative entries with sum at most $M_j$. A vertex is available at that level when every earlier entry for it exceeds $1/4$. The preceding budget bounds the number available by $16M_j$.

The [greedy algorithm](Proof774.lean#L7797) considers all possible groups with proposed words. Each receives a continuous weight in $[0,1]$. Full eligibility and matching label signs give weight one. Positive weight implies that each relevant earlier entry exceeds $3/8$, leaving room to move the input by $1/8$ and still satisfy availability. A positive group also constrains the signed label coordinates. Add the positive part of the weight minus the current maximum load on the group to every member. No load exceeds one, and some member reaches at least the weight.

A total load reaching $M=M_h$ would yield a forbidden list if a suitable low-error word existed. [`rounded_rows`](Proof774.lean#L7551) starts with a quarter of each increment. Its objective charges for all ordered pairs of distinct selected groups meeting at a vertex. The objective is affine in each selection variable, so rounding that variable to one of its endpoints need never decrease it. Repeating gives a list with at least $M/8$ singletons, at most $128M$ occurrences and at most $524288s^3M$ bit errors.

Here is the difficulty. The available sets themselves depend on the load choices. Taking a union bound over all profiles would lose the estimate. Instead the proof maintains a finite chain of odd degree over the still unresolved parameters.

## 4. The geometric step

[`alternative`](Proof774.lean#L2778) gives a choice between retaining degree on allowed faces and obtaining complementary degree next to failed faces. The chains consist of ordered lists with coefficients modulo two. A simplex contributes to degree only when successive coordinate sign tests cross. The proof uses boundary identities, separation by linear functionals and products of chains.

For the failed-face alternative, the output records barycentric weights on the old simplices. A vector supported on at most $L$ entries can be encoded by $2L+1$ moments. [`coord_inverse`](Proof774.lean#L6695) interpolates on the union of two possible supports. Taking a minimum over one support and a maximum over the other recovers each coordinate continuously. [`tile_box`](Proof774.lean#L7108) makes the weights vary arbitrarily little on each new simplex, preserving degree. Outputs sufficiently close to one center must come from old simplices sharing a vertex. That vertex supplies a single common profile for the counting test.

The remaining ingredient is [`Many.waist`](Proof774.lean#L6512). In a correspondence over the label cube of arbitrarily fine mesh and odd degree, it produces a common approximate output. After that output is chosen one may specify which coordinates to query and which quarter of their words are forbidden. When the dimension and query size fit the budget, a word outside that quarter still has at most $4096s^3M$ failed sign-margin tests at a nearby output.

The proof first obtains [a binary tree of antipodal choices](Proof774.lean#L4661) with a common approximate output. The walk maintains a point $X$ and a positive semidefinite matrix $Q$ starting at zero and the identity, respectively. A step replaces them by $X\pm v$ and $Q-vv^\mathsf{T}$. A [finite schedule](Proof774.lean#L5235) forces the residual trace below the required bound for every path. Completing the walk without the geometric constraints has an expected squared displacement bounded by the trace left at that stage.

Trigonometric estimates control the completed walk. At frequency $r$ the proof tracks sine and cosine of $r\cdot X$, multiplied by $\exp(-r^\mathsf{T}Qr/2)$. The accumulated errors tend to zero with the step size. Sign reflections preserve the limiting estimates. Soft bit probabilities given by trigonometric polynomials therefore approach the uniform word law. A [small-ball estimate](Proof774.lean#L6209) controls signs near zero. Together with the displacement bound this gives the required margin test. All choices are made at finite resolutions.

[`BoxCycle.select`](Proof774.lean#L7344) combines these facts. A cycle of failures would admit a word escaping the forbidden quarter for the common profile, while rounding forces it into that same quarter. Thus the cycle of successes exists.

## 5. Closing the feedback and choosing a color

On the successful cycle at level $h$ the total load is less than $M_h$. Subtract $1/4$ from each load and take the positive part. The resulting vector has at most $\lfloor4M_h\rfloor$ positive entries and still fits the budget. Encode it by moments. A continuous decoder clips all entries and normalizes the total, fixing such encoded vectors exactly.

[`JointBox.target`](Proof774.lean#L4404) imposes agreement with this vector up to $1/8$ while retaining degree over the remaining parameters. An entry of load one forces an input greater than $1/2$. [`stage_succ`](Proof774.lean#L8669) repeats the operation without losing the earlier successes.

Finally [`paint`](Proof774.lean#L8713) assigns each vertex the first level where its input falls below $1/2$. The last budget guarantees existence. Every assigned group is fully eligible. A common label on a forbidden group would force a load of one somewhere in it and contradict that vertex's assigned level. The palette depends only on $\delta$. [Rado selection](Proof774.lean#L124) therefore gives a coloring on the entire set. Each color class is dissociated.
