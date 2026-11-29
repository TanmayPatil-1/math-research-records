# Status index

Every record in this repository, with its verification-status label
(legend in [README.md](README.md)). The label at the top of each
record's `NOTE.md` is authoritative; this table is the index.

## Records

| Record | Status label | One-line content |
|---|---|---|
| `records/sun-conj-3.16-strip` | PROOF + EXACT COMPUTATION | An elementary strip result for Sun Conj. 3.16 (proof, all m, §2) plus exact margins over 293,924,880 (m, n) pairs at m = 41..5000, zero failures (§3). |
| `records/sun-conj-3.24-bound-extension` | EXACT COMPUTATION + HEURISTIC-NEGATIVE SCREEN | Sun Conj. 3.24(ii) verified to 5×10⁵, extending Sun's stated 3×10⁵; part (i) re-validated to 5×10⁵; modular-obstruction screen negative for all M ≤ 64 (negative computational result, §4). |
| `records/sun-prime-pell-extension` | EXACT COMPUTATION + INDEPENDENT CROSS-VALIDATION | Sun prime+Pell class n ≡ 120 (mod 210): 100M values beyond 5×10¹³ checked by the C search (zero failures); head and tail portions (220,002 values) independently cross-validated in Python. |
| `records/sun-60-verifications` | EXACT COMPUTATION (4 components) + PENDING EXACT CERTIFICATION (1 component) | Five domain-bounded verifications: Conj. 2.14(iii) exception set {25,35,44,46,105} within n ≤ 39,999; 2.10 equality exactly at n = 2, 26 within n ≤ 39,999; 2.3 tight cases (n = 1021: three witness pairs; n = 2617: one); 4.3(i)/4.10 margin tables. The 4.3(i) component used a probable-prime test for partition numbers and is marked pending exact primality certification in its note. Follow-up task: exact primality certification of the 122 prime partition values used by Conj. 4.3(i). |
| `records/a306477-verification` | INDEPENDENTLY REPRODUCED | An additional independent computational reproduction of the A306477 counterexample discovered during the OEIS Open research effort (discovery credit: Adamczewski / Epoch AI; an earlier independent replication is Scott Sun's), with exhaustive search-domain documentation. |

## Pending — placeholder folders, no content yet

These folders exist as placeholders only. Their content enters the
repository only after the program's standing publication gates clear.

| Folder | Intended record |
|---|---|
| `records/sun-a304081-exclusion` (+ `zenodo/sun-a304081/`) | A304081 exclusion record and its frozen Zenodo deposit package — pending a coverage-accounting audit pass. |
| `records/erdos-396-exclusion` | Erdős #396 exclusion record (50.6M candidates excluded, 0 witnesses) — pending gates. |
| `records/shallit-19-pierce-scan` | Shallit #19 Pierce exact scan data note — pending gates. |
| `records/erdos-64-annealing` | Erdős #64 C32 obstruction quantification, framed as superseded calibration data — pending gates. |
| `records/althofer-diagnostics` | Althöfer Prizes 1 & 2 diagnostics — pending gates. |

## Not housed here

Platform-tree Lean work (Erdős #132 / #19 steps) is published through
the fork `TanmayPatil-1/open-math-agents` as platform PRs, not in this
repository — see [README.md](README.md).

Unpublished and in-progress work is not listed in this index.
