# Finite obstructions for eight and nine distinct-sum generators

> Reading copy from [Erdos963-constructions.zip](Erdos963-constructions.zip). Code links to the archive refer to files inside it. Run the reproduction commands in the extracted directory.

**Tanmay Patil · Macedon · December 2026**  
Computer-assisted examples and interval maxima for [Erdős problem 963](https://www.erdosproblems.com/963). The calculations in this folder use exact integers. Lean verifies the upper bound at 170 and restricts equality to five possible sets. The checks that the examples work are computational.

Call a set *dissociated* if its subsets, including the empty set, have distinct sums. Define $M_k(n)$ to be the largest size of a subset of $[n]=\{1,\ldots,n\}$ with no dissociated $k$-subset.

## Two examples

- Start with $[91]$ and omit **80, 84, 85, 89, 90**. The remaining 86 integers have no dissociated eight.
- Start with $[170]$ and omit **158, 160, 161, 162, 163, 164**. The remaining 164 integers have no dissociated nine.

Each example has dimension exactly one below the forbidden size. The powers of two through 64 and 128, respectively, give the matching lower bounds. Thus the least numbers of distinct positive reals forcing a dissociated eight or nine are at least **87** and **165**.

A dissociated real set uses no zero and no opposite pair. Individual sign changes preserve dissociation, by cancellation of common terms in sums. Adjoining zero and all negatives therefore gives examples of sizes 173 and 329. Deleting elements yields examples at all smaller sizes. These give $f(n)\le7$ through 173 and $f(n)\le8$ through 329 for the real-valued problem.

## Exact results in bounded integer intervals

| $n$ | $M_8(n)$ | $n$ | $M_9(n)$ |
|---|---:|---|---:|
| 1–83 | $n$ | 1–160 | $n$ |
| 84–85 | 83 | 161 | 160 |
| 86 | 84 | 162–163 | 161 |
| 87–90 | 85 | 164–165 | 162 |
| 91–106 | 86 | 166–169 | 163 |
| | | 170–191 | 164 |

The first interval containing a dissociated $k$-set is tabulated in [OEIS A276661](https://oeis.org/A276661). Here the optimization continues beyond that first occurrence, allowing holes in the interval. No assertion is made about all larger intervals or priority.

## All five maximizers in the interval through 170

[The Lean proof](NineUpper.lean) uses 161 rows of nine integers and 1,007 intermediate claims. For each row it proves all 512 subset sums are different by checking that adding a member keeps the previous sums disjoint from their translate. Every obstruction must omit at least one number from each row. The proof branches on membership in the omitted set. Whenever several rows are disjoint outside the known present elements, each requires a different omission. This leaves only five possible patterns with at most six omissions.

| Omit these numbers from 1 through 170 |
|---|
| 154, 158, 161, 162, 163, 164 |
| 158, 160, 161, 162, 163, 164 |
| 156, 157, 161, 164, 165, 169 |
| 156, 158, 161, 164, 167, 169 |
| 156, 160, 161, 166, 167, 169 |

Lean proves the necessary list and the guarantee of nine at 165 numbers. The [separate check](Erdos963-constructions.zip) verifies that each displayed list meets every one of the 1,605 dissociated nine-subsets enumerated inside the interval. Thus each complement is an actual 164-point example. That sufficiency claim uses the exhaustiveness of the computation.

The [Lean replay log](upper9.log) records the axioms of both theorems. With Lean 4.33.1 and the pinned Mathlib dependency, run

~~~sh
lake update
lake exe cache get
lake env lean -j1 -M2300 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o NineUpper.olean NineUpper.lean
lake env sh -c 'LEAN_PATH="$PWD:$LEAN_PATH" leanchecker --verbose NineUpper'
~~~

## How the searches work

For a selected dissociated set $S$, store the signed sums
$$
\Delta(S)=\left\{\sum_{s\in S}\varepsilon_s s:\varepsilon_s\in\{-1,0,1\}\right\}.
$$
A new number $x$ can be selected exactly when it is outside this set. Selecting it replaces $\Delta$ by $\Delta\cup(\Delta+x)\cup(\Delta-x)$. This follows by considering the coefficient of $x$. The unused candidate list contains exactly the individually allowable smaller numbers. Consequently when two places remain, the only further tests on $x>y$ are $x-y$ and $x+y$ against the old $\Delta$.

[height.cc](Erdos963-constructions.zip) implements this recursion for eight using 128-bit words. At most six numbers have been selected before the last-pair test, and $6\cdot106<768$, the radius of its difference array. [height9.cc](Erdos963-constructions.zip) fixes the maximum first and uses 64-bit words. Its radius is 1,408 and $7\cdot191<1408$. The programs visit subsets in decreasing order, skipping branches with too few choices. They use different mask layouts. Both give the same 56,911 eight-subsets through 100. There are 390,598 through 106. The nine-subset search gives none through 160 and 34,353 through 178. A second run finds another 902,834 with maxima from 179 through 191, giving 937,187 through 191.

For a chosen interval, regard every dissociated $k$-subset as a forbidden row. Its omitted elements must meet each row. Branch on the first chosen omission in an unmet row, forbidding earlier alternatives in that branch. A family of disjoint remaining rows forces at least that many omissions. In the C++ version, a second bound uses the sum of the largest remaining vertex frequencies. The [Python version](Erdos963-constructions.zip) works with masks of rows. [A second implementation](Erdos963-constructions.zip) uses ordinary lists of nine indices and the C++ frequency bound to confirm the nine-set omission maxima, assuming the same enumerated rows. Enlarging the interval by one increases $M_k$ by at most one, so at each endpoint testing a single improvement suffices.

The [audit](Erdos963-constructions.zip) checks the sizes, maxima and uniqueness of stored rows, verifies every row using ordinary subset-sum masks, compares both eight-set computations and repeats the nine-set omission search. Its check of the eight-set upper bounds beyond 91 uses the recorded C++ output. Full regeneration repeats the underlying searches. [extend9.py](Erdos963-constructions.zip) verifies every additional nine-set directly, confirms the endpoint counts, checks every new positive example against the recorded rows and compares the optimization logs to the Python results through 178. For larger endpoints the upper bounds use the C++ omission search. Full verification of the exclusions requires rerunning that search.

The [direct checker](Erdos963-constructions.zip) searches inside each example from scratch without reading any row files. The [nine-element driver](Erdos963-constructions.zip) obtains only the claimed maximum and omissions from the final audit line.

## Reproduction

Use Python 3.9 or newer with assertions enabled, a little-endian system, a C++17 Clang compiler supporting 128-bit integers, and a POSIX shell.

~~~sh
shasum -a 256 -c SHA256SUMS
python3 -B audit89.py --regenerated
python3 -B options9.py
python3 -B extend9.py
python3 -B witness.py
python3 -B direct9.py
~~~

For a complete rebuild use `sh reproduce89.sh`. It writes to a new temporary directory and enables undefined-behavior checks in the C++ programs. Allow a day or more for the full run on a single core, particularly for the direct nine-element search. The small tests returning False are positive controls in intervals known to contain a dissociated subset. CPU times vary.

Each binary row uses little-endian bit $i$ for integer $i$. The files beginning with all use 24 bytes per row. The independent d8 file uses 16 bytes. The empty file for maxima through 160 is intentional. Verification requires the code and the search outputs together.

Tanmay Patil directed the work. OpenAI Codex produced the proofs, software and text. Code is under MIT and text under CC BY 4.0.
