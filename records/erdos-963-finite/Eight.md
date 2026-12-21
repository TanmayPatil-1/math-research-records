# The unique 86-point obstruction in the integers from 1 to 91

> Reading copy from [Erdos963-eight.zip](Erdos963-eight.zip). Code links to the archive refer to files inside it. Run the reproduction commands in the extracted directory.

**Tanmay Patil · Macedon · December 2026**  
A finite result for [Erdős problem 963](https://www.erdosproblems.com/963), formalized in Lean 4.33.1 with Mathlib.

Remove **80, 84, 85, 89 and 90** from the integers 1 through 91. Every eight members of the resulting set have two different subsets with the same sum. Seven members can have all subset sums distinct, as the powers of two from 1 through 64 show.

The five omissions are forced. Every set of at least 86 integers in this interval with no dissociated eight is the displayed set.

| Statement | Lean declaration |
|---|---|
| Every 87 integers in the interval contain a dissociated subset of at least eight elements. | [Eight.force_eight](EightTop.lean) |
| Only one 86-element set could be an exception. | [Eight.only_possible](EightTop.lean) |
| That set works. Its dimension is at most seven. | [Eight.no_eight](Eight.lean) |
| Its uniqueness in the interval follows in both directions. | [Eight.unique_91](Eight.lean) |
| The eighth positive-real threshold is at least 87. | [Eight.positive_lower](Eight.lean) |
| Adjoining zero and all negatives gives 173 distinct integers with no dissociated eight. | [Eight.symmetric_bound](Eight.lean) |
| For each $n\le173$ there are $n$ distinct reals with no dissociated eight. | [Eight.real_lower](Eight.lean) |

The positive-real threshold is the least size forcing a dissociated eight in every positive-real input. This work gives a lower bound on that threshold. The interval restriction is essential to the upper bound and uniqueness statement.

## Why the proofs work

For the existence proof, the current state stores a candidate mask and a second mask of certified differences of two subset sums of already selected elements. The initial difference is zero. On selecting $x$, copy each difference with shifts of $0$, $x$ and $-x$. Remove a candidate equal to a certified difference, since inserting it would force two subset sums to agree. The branch skipping $x$ keeps the old difference mask. The [soundness proof](EightTheory.lean) needs only that recorded differences are genuine. Losing a bit at the edge of a shift cannot certify a false exclusion.

The [search](EightBase.lean) starts at 86 candidates with a request for eight elements. Its proof is split at branch points. Each leaf is proved by Lean kernel evaluation. The branch theorem assembles these leaves with the exact two child masks. The [generator](generate.py) chooses the cuts and writes Lean source. A programming error in a cut does not give a proof, since Lean must check the masks and the conclusion at the root.

The upper bound has a shorter independent proof in [EightTop.lean](EightTop.lean). It supplies 97 eight-element rows. The proof for each row checks that adding each number keeps the previous subset sums disjoint from their translate. The omitted set must meet every row. A tree of 317 claims splits on whether specific values are omitted. At a leaf several rows may be forced to use distinct further omissions, or a row may have no possible omission. With at most five omissions only the displayed choice remains. This upper-bound argument does not rely on the large generated calculation.

The [sign argument](EightSymmetric.lean) shows that a dissociated subset cannot contain zero or a pair of opposite numbers. Taking absolute values preserves its size and dissociation. This transfers the obstruction to all sizes up to 173 over the reals.

## Replay

Use the pinned Lean toolchain, a recent Python 3 with assertions enabled, Git, a POSIX shell and shasum. From this directory run

~~~sh
lake update
lake exe cache get
lake env sh replay.sh
~~~

Allow several hours and local disk space for Mathlib and the temporary proof modules. The generated Lean sources occupy about 116 MiB. The script regenerates 443 modules plus their joining proof and checks the generated file digests before compilation. It compiles and replays each module with one Lean worker. To resume an interruption, run the script again. The part builder reuses a result only if the base object, source and compiled object match its verification record. Delete the proof-logs directory or start from a clean copy to force a complete replay.

The principal verification consists of 169,877,203 nonempty search states. The computational lemmas use ordinary kernel evaluation and the proofs are replayed with leanchecker. The final mathematical statements use only the standard axioms propext, Classical.choice and Quot.sound. The generators and their elapsed times play no part in the logical assumptions.

## Scope and credit

This extends the [earlier seven-element construction](https://github.com/TanmayPatil-1/math-research-records/tree/ee1c5f4be7cceb8da1b783d1abd5c0b37176d538/records/erdos-963-seven). The classical problem of minimizing the maximum of a *single* dissociated eight-set is related, but has a different quantifier. Here the question is how many numbers can be kept while avoiding **every** such set. No claim of priority or solution for arbitrary $n$ is made.

Tanmay Patil directed this work. OpenAI Codex produced the proofs, programs and text. Code is under MIT and text under CC BY 4.0.
