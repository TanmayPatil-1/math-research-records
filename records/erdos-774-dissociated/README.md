# Dissociated partitions from proportional extraction

**Proposed proof for review · 20 December 2026 · Version 1**

[Read the nine-page manuscript](erdos-774.pdf) · [LaTeX source](erdos-774.tex) · [Verification notes](VERIFICATION.md)

[Erdős problem 774](https://www.erdosproblems.com/774) asks whether every proportionately dissociated set of positive integers can be partitioned into finitely many dissociated sets. A set is dissociated when its finite subsets have distinct sums. The hypothesis gives a fixed $\delta>0$ such that every finite sample contains a dissociated subset of size at least $\delta$ times the sample size.

This manuscript proposes a **positive answer**. The argument applies to subsets of an abelian group and gives a bound depending only on $\delta$. For $0<\delta\le 1$, take an integer $t\ge64$ with $\delta\ge2^{-t/2}$. The proposed bound is $b2^b$ classes with $b=2^{4t}$. The size of this bound makes it impractical for computing a partition.

The key difficulty is choosing a single coloring that works at every level. The available elements at each level depend on choices made at the other levels. Section 5 controls the probability of failure for any fixed input. Sections 2 and 3 use an odd-degree argument to carry that estimate through the changing inputs. Section 6 combines the steps.

**Review status.** The argument is offered for mathematical scrutiny. The complete theorem has not been verified in Lean or independently reviewed. This posting records a dated proposal. It makes no claim about historical priority, acceptance or the official status of the problem.

**Credit.** Tanmay Patil directed the research and authorized publication under [TanmayPatil-1](https://github.com/TanmayPatil-1). OpenAI Codex developed the argument, drafted the manuscript and wrote the checks. Gromov's treatment of families of cycles and Klartag's convex partitions inform the geometric step. Mark Lewko proved the bounded-exponent case of the Sidon decomposition problem before this work. See the references in the manuscript and the [review notes](VERIFICATION.md).

The manuscript and notes use the repository's [CC BY 4.0 license](../../LICENSE-NOTES). The accompanying check script uses the [MIT license](../../LICENSE-CODE).
