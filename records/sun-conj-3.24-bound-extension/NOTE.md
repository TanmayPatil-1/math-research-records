**Verification status: EXACT COMPUTATION (verification, §2–§3) + HEURISTIC-NEGATIVE SCREEN (modular-obstruction screen, §4)**

# Sun Conjecture 3.24 — part (ii) verification extended 3×10⁵ → 5×10⁵

## 1. The conjecture

Z.-W. Sun, "Problems on Combinatorial Properties of Primes"
(arXiv:1402.6641), Conjecture 3.24 (p. 14, dated 2014-05-22):

> (i) Any integer n > 3 can be written as a + b with a and b in the set
> {k > 0 : the inverse of k mod p_k is prime}, where the inverse of
> k mod p_k refers to the unique x ∈ {1, …, p_k − 1} with
> kx ≡ 1 (mod p_k).
> (ii) Every n = 2, 3, 4, … can be written as a + b with a and b in
> the set {k > 0 : k is a primitive root modulo p_k}.

Sun's stated verification (Remark 3.24): part (i) for n up to 10⁸,
part (ii) for n up to 3 × 10⁵. Related OEIS sequences: A242753 (part
(i) representation counts), A242748 (part (ii)).

## 2. What was computed

Both sets were built exactly for all k ≤ 500,000 (p_k up to
7,368,787):

- S1 (part (i) set): 36,713 of 500,000 values, density ≈ 0.0734.
- S2 (part (ii) set): 186,815 of 500,000 values, density ≈ 0.3736.

Representation margins are **ordered** representation counts,
computed exactly by FFT convolution of each set's indicator vector
with itself: the margin of n is #{(a, b) ∈ S × S : a + b = n}, in
which the two summands are distinguished by position, and a
diagonal pair (a, a) — possible only for even n — contributes 1.
(The OEIS comparison in §3, by contrast, uses **unordered** counts
#{(a, b) : a ≤ b}, matching Sun's published sequences.)

- **Part (i): zero failures for all n ∈ [4, 500,000].** This range is
  inside Sun's 10⁸, so for part (i) this is validation, not new
  territory. Margins grow steadily: the minimum over
  100,000 ≤ n ≤ 500,000 is 592 (at n = 102,548); the mean over that
  domain is ≈ 1,733. The tight cases are all small: exactly three
  values in the whole range, n = 4, 26, 36, have a single ordered
  representation.
- **Part (ii): zero failures for all n ∈ [2, 500,000]** — this
  **extends Sun's stated verification bound for part (ii) from
  3×10⁵ to 5×10⁵**. Margins are large: the minimum over the
  extension domain **300,001 ≤ n ≤ 500,000** is 41,298 (attained at
  n = 300,030); the mean over that domain is ≈ 55,826.

## 3. Validation against Sun's OEIS values

The external comparison consists of exactly the following six
published values (point values, not a range): unordered
representation counts reproduce Sun's OEIS values exactly —
A242753 a(11) = a(36) = a(46) = 1 (part (i)); A242748 a(6) = a(7) =
a(15) = 1 (part (ii)).

## 4. Modular-obstruction screen (negative computational result)

A classical covering/obstruction argument needs a fixed modulus M
and a residue class that no usable element hits. The screen tested
this empirically: for **every** modulus M = 2, …, 64 (using
k ≤ 200,000), both S1 and S2 hit **all** M residue classes, and both
sumsets S+S cover **all** residue classes mod M. No residue gap and
no sumset gap at any modulus screened.

The screen was run on the k ≤ 200,000 prefixes of S1 and S2 — the
conservative direction. Those prefixes are subsets of the full
k ≤ 500,000 sets, and residue coverage is monotone under supersets:
any residue class (or sumset class) hit by a prefix is hit by the
full set. Full coverage by the prefixes therefore implies full
coverage by the full sets, so the smaller range weakens nothing.

The conclusion of this component is exactly the following, and
nothing stronger:

> No modular obstruction was detected by the specified
> residue-class screening procedure for moduli M ≤ 64. This does
> not exclude obstructions at larger moduli or alternative modular
> arguments.

This component is classified as a **negative computational result**
(label: HEURISTIC-NEGATIVE SCREEN), not as a proof that a modular
obstruction is structurally impossible.

## 5. What this record is not

This is a verification extension and a negative obstruction screen.
It is not a proof of Conjecture 3.24, and it does not extend part (i)
beyond Sun's range.

## Source

Working record: `sun60/FEASIBILITY_316_324.md` (§Conjecture 3.24) in
the program archive, 2026-11-27. Provenance: Bucephalus agent,
directed by Tanmay Patil — see the repository's
[ATTRIBUTION.md](../../ATTRIBUTION.md).
