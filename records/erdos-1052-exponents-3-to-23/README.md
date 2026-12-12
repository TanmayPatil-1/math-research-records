# Private Erdős #1052 follow-up (version 2)

## Contiguous interval 3 ≤ b ≤ 23

Let P = 25893760589. No even unitary perfect n has v_P(n)=128,
v_5(n)=4, 3 ≤ v_3(n) ≤ 23, and every other odd prime occurring
only to exponent one. The theorem fixes these exponents and this prime support restriction. The general Erdős #1052 finiteness question remains open.

The identity ∏(p^e+1)=2n over the exact prime powers implies every
simple odd prime has exactly one incoming occurrence with multiplicity
one. The forced-factor scan starts from 3^b+1, 5^4+1 and the divisor
257 of P^128+1. Exact factorization of simple-prime successors
gives a forbidden repeated or colliding prime for b=8,9,10,12,
14,15,16,17,18,19,20,21,22,23. Omitting the unknown factors of
P^128+1 and the 2-hub is sound for these contradictions, which
already occur among forced sources.

The seven survivors are handled by exact rational product comparisons:

| b | Certified product upper bound | Required product lower bound | Proof and checker |
|---|---:|---:|---|
| 3,4 | 1.163404832138 | 1.176452636718 | [Proof](b3-b4/proof.md) and [checker](b3-b4/audit_exact.py) |
| 5 | 1.637448903976 | 1.654384942641 | [Proof in prior note](prior-3-5-note.md) and [audit](b5/adversarial.cjs) |
| 6 | 1.538021111452 | 1.588198942573 | [Proof](b6/proof.md) and [independent check](b6/independent.cjs) |
| 7 | 1.630536491338 | 1.654384942641 | [Proof](b7/proof.md) and [independent check](b7/independent.cjs) |
| 11 | 1.348570566689 | 1.395888584974 | [Proof](b11-b13-b23/proof.md) and [checker](b11-b13-b23/check.py) |
| 13 | 1.253573509276 | 1.256299745197 | [Grouped proof and checker](b11-b13-b23/proof.md) and [independent proof and checker](b13-independent/proof.md) |

## Separate periodic exclusion b ≡ 17 (mod 34)

In the same restricted family, any positive exponent b in this class is impossible. The first member beyond the contiguous interval is b=51. Modulo the prime 307, 3⁸≡114, 3¹⁶≡102 and 3¹⁷≡−1. The order divides 34, does not divide 17, and is not 2 since 3²≡9. Thus ord₃₀₇(3)=34, and 307 divides 3ᵇ+1 in the stated class. The identity ∏(pᵉ+1)=2n forces 307 into n as a simple prime, so 307+1=4·7·11 supplies one factor of 11.

Modulo 257, the residues of P raised to 1, 2, 4, 8, 16, 32, 64 and 128 are 65, 113, 176, 136, 249, 64, 241 and 256, respectively. Hence 257 divides P¹²⁸+1 and is forced into n as a simple prime. Its successor 258=6·43 forces the simple prime 43, whose successor 44=4·11 supplies a second factor of 11. The two distinct source factors contradict v₁₁(2n)=1. This periodic result is certified by the displayed elementary argument.

## Provenance and replay

The [prior public 3–5 note](prior-3-5-note.md) is included as the baseline. The forced collision scan and the new leaves at 6, 7, 11 and 13 combine with those earlier cases to give the interval follow-up. The unrestricted [Erdős #1052](https://www.erdosproblems.com/1052) question asks about finiteness across all unitary perfect numbers.

The earlier independent checker covers 3 and 4. Separate packing implementations cover 5, 6, 7 and now 13. For 13, the [Node checker](b13-independent/check.cjs) tests disjoint closure packing at cutoff 8,000 and gives the independent outward-rounded comparison 1.255663761604 < 1.256299745197. The [saved receipt](b13-independent/replay.txt) records this check. The grouped 11 case has source inspection and replay evidence. The forced scan and the combined checker both verify the 23 collision.

Run `bash replay.sh` after extracting. The entry point verifies SHA-256 hashes and compares the output of all ten checker runs with the bundled receipts. It uses Bash, Python 3 with NumPy for the 3–4 sieve, Node.js and standard command-line tools. Tested with Python 3.12.16, NumPy 2.3.5 and Node.js v24.22.3. Once those tools are present, the replay uses no network or workspace files outside the extracted directory. See [SHA256SUMS](SHA256SUMS) for the file manifest.
