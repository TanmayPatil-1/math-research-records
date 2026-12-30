# Verification guide

[Return to the papers](NOTE.md)

Use the commands below from each extracted ZIP's top directory. Read its README for exact theorem names, hypotheses, dependencies and longer replays. The formal packages pin Lean 4.36.0. The scripts use Python 3.11, with Bash and a C++ compiler for some checks. A successful replay verifies the formal statements and selected finite instances. It does not establish every written deduction or the interpretation of an encoding.

From the directory containing this guide, check the files with `shasum -a 256 -c SHA256SUMS`. Each review ZIP also contains its own checksums.

| Package | Starting command | Lean modules / axiom reports | Scope and limits |
|---|---|---|---|
| [Essential quartets v2](packages/Essential-quartets-v2-review.zip) | `python3.11 -IB replay.py` | 105 / 594 | Includes the three limits. The finite searches have their own checks. |
| [Short obstruction proof](packages/Quartet-obstruction-proof.zip) | `cd Lean && python3.11 -IB verify.py` | 31 / 159 | Smaller proof of the leading term for minimal incompatibility. |
| [Forests](packages/Forest-quartets-review.zip) | `python3.11 -IB replay.py` | 93 / 536 | Formal path results, a written fixed-host analysis and a separate compiled checker for 30 binary LRAT certificates. |
| [Polygons](packages/Polygon-saturation-review.zip) | `python3.11 -IB replay.py quick` | 114 / 660 | The limit and stability arguments are written. The README gives the longer finite runs. |
| [Single list](packages/Single-list-quartets-review.zip) | `bash verify.sh` | 73 / 461 | Full finite checks cover 70,090 trees over 20 inputs. |
| [Disjoint lists](packages/Disjoint-arm-quartets-review.zip) | `bash verify.sh full` | 94 / 610 | Formal row bounds, conditional implications and arithmetic. Written realization and counting arguments remain to review. |
| [Partial-split locality](packages/Partial-split-locality.zip) | `cd Lean && python3.11 -IB verify.py` | 329 / 1,584 | Includes the above-boundary threshold and constructions. |
| [Threefold boundary](packages/Partial-split-boundary.zip) | `python3.11 -IB Checks/replay.py` | Shared locality library | Two enumerators check small cases under a shared written reduction. |

The counts describe the included transcripts. Shared modules occur in several archives. The disjoint-list checks cover 27,365 distinct deletion witnesses across four examples. The supplement adds 1,019 tree checks and 271,740 local patterns. These tests check the construction on finite inputs. The very large threshold in the general result belongs to the written proof.

## Crossed tests

[Binary rank](lean/BinaryCoordinates.lean) · [Products](lean/SupProduct.lean) · [Branch conditions](lean/SupBranches.lean) · [Bound](lean/SupCross.lean) · [17 axiom reports](lean/axioms.txt)

Run `sh lean/replay.sh` from this directory with Lean 4.36.0 and leanchecker. It compiles four modules in a temporary directory and replays each one in the kernel. The expected reports use only propext, Classical.choice and Quot.sound, or no axioms.

The statement `Five.Universal.crossed_bound` concerns an ordered list of queries with witnesses. Each witness has disjoint supports U and W represented in one common t-coordinate binary frame, subsets A of U and B of W, and active cut S equal to their union. Its own query ab|cd has a,c in U and b,d in W. It evaluates to one on S and zero on A, U minus A, B and W minus B. Earlier queries must evaluate to zero on the active cut and all four branch cuts of every later witness.

For any query and witness under those branch conditions, multiply the active-cut evaluation by the four membership bits U(a)U(c)W(b)W(d). When this product of bits is one, the two U labels must fall on opposite sides of A, and the two W labels on opposite sides of B. The two binary differences S(a)+S(b) and S(c)+S(d) are then equal. Their product reduces to the first difference. When any membership bit is zero the masked evaluation vanishes.

The resulting evaluations still have a unit diagonal and vanish above it. Each factors through four t-coordinate vectors and one n-coordinate active cut, so binary rank bounds the list length by n t⁴. Applying the lemma to any particular family requires the common frame and the branch and ordering conditions.
