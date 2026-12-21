# Seven distinct-sum generators and a sharp 45-point obstruction

**Tanmay Patil · Macedon · December 21, 2026**  
Lean 4.33.1 with Mathlib. This is a finite result for [Erdős problem 963](https://www.erdosproblems.com/963).

Remove **40 and 45** from the integers 1 through 47. The remaining 45 numbers contain no seven whose 128 subset sums are all distinct. They contain six such numbers, the powers of two from 1 through 32. The empty subset is included throughout.

The omissions are forced. Among subsets of the integer interval $[1,47]$, this set is the **unique** largest example with no dissociated seven-element subset.

| Claim | Formal theorem |
|---|---|
| The displayed example has 45 positive integers and every dissociated subset has size at most six. | [Seven.no_seven](Seven.lean) |
| The seventh positive-real threshold $m_7$ is at least 46. | [Seven.positive_lower](Seven.lean) |
| The unique obstruction of size at least 45 in $[1,47]\cap\mathbb Z$ is the displayed example. Every 46-subset forces seven. | [Seven.unique_47 and Seven.force_seven](Sharp47.lean) |
| For every $n\le91$ some $n$ distinct real numbers have no dissociated seven-element subset. Equivalently $f(n)\le6$ throughout this range. | [Seven.real_lower](Symmetric.lean) |

The unrestricted value of $m_7$ and the all-size inequality in #963 remain open in this work. In particular, the uniqueness claim includes an interval hypothesis.

**A larger class of real inputs.** The [extension argument](Extensions.md) gives a separate computer-assisted classification. If a positive real set contains $u,2u,\ldots,20u$ for some $u>0$ and avoids a dissociated seven, then its size is at most 45. At size 45 there are exactly six possibilities up to scaling. The proof uses [an unbounded reduction](prefix.py) and [a finite calculation](interval.py). This additional result is outside the Lean theorems.

## Why two omissions suffice and why they are forced

A set is dissociated if its subset sums are distinct. If a selected set already realizes two sums whose difference is $x$, adjoining $x$ creates a collision. [SevenKernel.lean](SevenKernel.lean) uses this observation to certify the example. It stores the remaining candidates in one integer and witnessed differences in another. A set bit at position $i$ in the second integer represents a difference $i-256$. Selecting $x$ permits both translations of these differences by $x$ and $-x$. The checker branches on skipping or selecting a candidate. It removes newly forbidden candidates after each selection.

[Seven.lean](Seven.lean) proves that every bit used for pruning has a witness. Dropping a difference outside the stored range is harmless. The checker can only prune using a difference it has actually recorded. The proof is split into 1,043 small lemmas so the kernel can check it with limited memory. The calculation uses kernel reduction throughout.

For uniqueness, the following six rows are enough.

~~~text
20 31 37 40 42 43 44
23 26 29 35 45 46 47
22 33 40 41 42 44 47
21 32 39 40 41 43 46
20 32 38 41 43 44 45
20 31 38 39 40 42 45
~~~

Each row has 128 distinct subset sums. A set avoiding every dissociated seven must therefore miss an entry in each row. The first two rows are disjoint, so a set of at least 45 in the interval misses exactly one from each of those rows. Of the 49 pairs of omissions, only $(40,45)$ meets all four remaining rows. [Sharp47.lean](Sharp47.lean) checks the six powersets, the 49 pairs and the implication for every subset of the interval.

Finally, adjoin all negatives and zero to the example. A dissociated set cannot contain zero or both signs of a number. Changing individual signs translates the set of subset sums, preserving dissociation. Thus the 91-element symmetric set has no dissociated seven. Taking subsets and casting to the reals proves the last line of the table.

## Reproduction

From this directory with Elan installed, run

~~~sh
lake update
lake exe cache get
lake env sh replay.sh
python3 -B check.py
python3 -B interval.py
~~~

The script compiles the four Lean files sequentially with implicit variables disabled and warnings treated as errors, then runs Lean's independent replay tool. The Mathlib revision is pinned in [lakefile.toml](lakefile.toml). The main theorems use only the standard axioms of propositional extensionality, classical choice and quotient soundness. On a laptop the large kernel computation and its replay can each take several minutes.

[check.py](check.py) is a separate Python check using ordinary subset sums. It finds exactly 25 dissociated seven-subsets of the interval and tests all pairs of omissions. The Lean proof works from its own definitions and does not invoke Python.

## Context and credit

[Fabian Arevalo's note](https://fabianarevalo.com/dissociated-subsets) gives the positive-threshold formulation and a 24-point obstruction for six generators. [Our earlier fifth-threshold submission](https://github.com/farev/Matematica/pull/2) addresses a different value of $k$. The seven-point row starting with 20 and 31 above lies in $[1,44]$, yet omitting two carefully chosen entries permits a 45-point set with no such row. This gives a gap of at least two between the positive forcing threshold and the least possible maximum of a dissociated seven-set.

Tanmay Patil directed this AI-assisted work under the GitHub account TanmayPatil-1. OpenAI Codex developed the search, proof files and text. The sign-change argument adapts our earlier work on #963. The result is offered for review without a claim of priority. The repository's MIT license covers the original code and CC BY 4.0 covers the note.
