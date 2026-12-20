# Review notes for version 1

**Status on 20 December 2026** · Proposed mathematical argument. Independent review and full formalization remain outstanding.

## Points to check

1. **The target.** Compare [the formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/774.lean) with Theorem 1. A uniform finite palette allows the compactness step for the infinite problem. The theorem uses the original extraction constant on every subset.
2. **Coincidence in Lemma 2.** The binary tree acts freely on the normal vectors. Count one copy of each orbit of product cells. Using the pushforward of the entire product cycle over a field of characteristic two would lose the parity needed here. The final count uses one orbit of pole configurations and an odd number of inverse images per leaf.
3. **Support in Lemmas 3 and 4.** The cap products must preserve the specified relative boundary. Check the support of the correcting cochain in Lemma 3 and the collar around the zero equation in Lemma 4. Each cut reduces the dimension of the cycle retained for the next step.
4. **Repeated terms in Lemma 5.** The fractional matching charges a vertex only when it occurs at the primary level. Repeated outside terms are allowed. The proof keeps their multiplicities by signed vertex, level and proposed label. It also charges primary bit changes separately for every occurrence.
5. **Order of choices in Section 6.** At each point of the retained polyhedron the input masks are fixed. The probability estimate is applied there before the next cut. The argument never takes a union bound over all input masks or presumes their independence from the labels.

## Checks and limitations

With Python 3, run `python3 -B check.py --integrity` from this folder. The recorded output on the version 1 files is

```text
Listed file digests match.
Scalar budget and threshold checks passed.
Signed label recovery checked on 65536 inputs.
Fractional matching update checked on 16384 weight lists.
Tree action and contrast checks passed for 138 automorphisms.
These checks do not verify the full proof.
```

The recovery cases use the triples $(1,2,4)$ in the integers and $(3,5,1)$ modulo 13 with four labels, all signs, all per-vertex flips and all labelings. The load test uses the seven nonempty subsets of three elements with each weight in $\{0,1/3,2/3,1\}$. The tree test covers complete binary trees of depths one to three. No simulation or finite enumeration is used as a premise of Theorem 1. The digest file checks consistency only.

The LaTeX source compiles with `tectonic erdos-774.tex` in a separate working directory. The archived PDF adds a running header and footer. The mathematical text is the same.

## Sources and provenance

- [Erdős problem 774](https://www.erdosproblems.com/774) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/774.lean) supply the target.
- [Gromov, Isoperimetry of waists and concentration of maps](https://www.ihes.fr/~gromov/wp-content/uploads/2018/08/waists.pdf), especially Sections 5 and 6, and [Klartag, Convex geometry and waist inequalities](https://arxiv.org/abs/1608.04121) are the main geometric predecessors. Lemma 2 gives the particular weak estimate used here, including the version for a relative cycle.
- [Hatcher, Algebraic Topology](https://pi.math.cornell.edu/~hatcher/AT/ATpage.html) covers the relative homology operations. The variance argument uses the classical [Brunn–Minkowski inequality](https://faculty.gardner.wwu.edu/gorizia12.pdf).
- [Lewko, The Sidon decomposition problem in abelian groups of bounded torsion](https://arxiv.org/abs/2606.06669) records the earlier bounded-exponent result.
- The search also consulted the [Erdős Problems wiki on dissociated extraction](https://erdosproblems.ai/wiki/research/erdos_774/proof_sketch) and [work on the covering question](https://erdosproblems.ai/wiki/research/dissociated_covering_attack/proof_sketch), which describe finite formulations and attempts at a counterexample. No result claimed here relies on the correctness of those working notes.

OpenAI Codex carried out the search and developed the proposed proof under Tanmay Patil's direction. This record has no external referee report.
