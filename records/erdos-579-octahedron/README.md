# A lower bound of 1/16 for the Ramsey–Turán density of the octahedron

**LEAN-VERIFIED · Tanmay Patil · 20 December 2026 · Lean 4.33.1**

OpenAI Codex developed the argument and wrote the proof under Tanmay Patil’s direction.

For every real $d<1/16$, every $c>0$ and every natural number $N$, there is a finite simple graph on $n\ge N$ vertices with

$$
K_{2,2,2}\not\subseteq G,\qquad e(G)\ge d n^2,\qquad \alpha(G)<cn.
$$

Here $e(G)$ counts unordered edges and $\alpha(G)$ is the largest independent set size. Containment means ordinary subgraph containment, even when extra edges are present. The coefficient $1/16$ is a limiting lower bound. The theorem allows every fixed smaller coefficient. It does not establish sharpness or assert the finite inequality at equality.

[Jordan with OpenAI Codex](https://conjectures.io/results/e4934265-aa96-4bf5-a3c0-d01153dfcfaa) gave the first disproof of [Erdős problem 579](https://www.erdosproblems.com/579), with coefficient $3/2048$. The improvement here concerns the quantitative question. With the [upper bound of Erdős, Hajnal, Sós and Szemerédi](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0579), the interval becomes $[1/16,1/8]$ in the $e(G)/n^2$ convention. Only the lower bound and disproof are proved in this record.

## Read and check

- [Proof guide](NOTE.md) explains the construction, its dependence on the parameters, and how to find each step in the Lean source.
- [Proof579.lean](Proof579.lean#L2752) ends with `Octa.octahedron_density` and `OMA.disproof`. The former states the full bound using [the catalogue definition of the octahedron](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/579.lean). The latter directly negates `Erdos579.erdos_579` by instantiating the bound at $1/32$.
- [Local checker result](local-verdict.json) records a passing run of the [Open Math Agents checker](https://github.com/lefttosolve2/open-math-agents/blob/95f612d54c359d350b5b1b4f34e242a5e91ae9aa/tools/check.sh) with a [pinned catalogue](https://github.com/lefttosolve2/open-math-agents/blob/532a5afe79a78fae644422a0ee94b491f3d0faf1/data/catalog.json). The checker calls the same bytes `proofs/Erdos579.erdos_579.lean`. An `open` label there describes the catalogue entry. The prior disproof is documented above.
- [Replay record](verified.json) covers a fresh compile, kernel replay and axiom reports for every theorem in this file. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The catalogue contains unfinished proof bodies. The dependency audit rules out relying on them.
- [Provenance](NOTICE) records prior contributions and AI use. This is a machine-checked research record. The local checker result carries no claim of upstream acceptance, independent mathematical review or historical priority for the numerical bound.

## Reproduce

From this folder, `python3 -B check_package.py` checks the file list, SHA-256 manifest and consistency of the reports without invoking Lean. The manifest detects changes relative to the supplied digests. It does not authenticate the archive.

For a fresh verification, use Git, Python 3.9 or newer and Elan with sufficient space for the Mathlib cache. Run in a POSIX shell from this folder.

```sh
fc=$(mktemp -d)
git clone https://github.com/google-deepmind/formal-conjectures.git "$fc"
git -C "$fc" checkout --detach 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd "$fc" && lake exe cache get)
python3 -B verify.py --fc "$fc" --report recheck.json --logs recheck-logs
```

An existing checkout at the same revision with the pinned dependencies also works. [verify.py](verify.py) checks the revisions and tracked source files, builds the imported module, and copies the proof into a fresh temporary directory. It treats compilation warnings as errors except for the missing module docstring check, since the upstream submission wrapper supplies that docstring. It runs `leanchecker --verbose Proof579` on the compiled module and queries Lean about each theorem's dependencies. This trusts Lean and its imported libraries. No account or API key is needed.
