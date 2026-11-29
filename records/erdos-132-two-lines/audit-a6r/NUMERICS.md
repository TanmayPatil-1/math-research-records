# A6-R Stage I — Finite-instance recomputation (NUMERICS)

Instance as described in the pinned manuscript (`publication/two-lines-final.tex`, line 135, paragraph "A finite instance."): 106 points on each of two aligned unit-spaced rows, squared height 105. Rows: (i, 0) and (j, sqrt(105)) for i, j = 0..105. Recomputed from first principles in exact integer arithmetic on squared distances by `recompute_instance.py` in this directory; no numbers were copied from any prose report. A distance is rare if its multiplicity is at most n = 212 and heavy if it exceeds 212 (the manuscript's definitions).

Result: every figure agrees with the manuscript and with the mapping pinned in the GPT A6-R ruling (11 -> 394, 13 -> 382, 19 -> 354, 53 -> 214 — note this is the reverse of the order in which the manuscript lists the shared lengths, 53, 19, 13, 11; the recomputation is the arbiter and confirms the ruling's mapping). No disagreements.

Full output of `python3 recompute_instance.py`:

```
points n = 212 (two rows of 106), squared height = 105
total unordered pairs = 22366  (expected 22366)
distinct distances = 207  (expected 207)
rare distances (multiplicity <= 212) = 203  (expected 203)
heavy distances (multiplicity > 212) = 4  (expected 4)
heavy length -> multiplicity mapping (length = sqrt of squared distance):
  11 -> 394   (squared distance 121)
  13 -> 382   (squared distance 169)
  19 -> 354   (squared distance 361)
  53 -> 214   (squared distance 2809)

shared (cross-row realised, integer-length) pairs (d, s) with s^2 = d^2 - 105:
  d = 11, s = 4: s^2 = 16 = 11^2 - 105 = 16  exact: True; total multiplicity 394 = within-row 190 + cross-row 204 (cross-row pairs have horizontal offset s = 4)
  d = 13, s = 8: s^2 = 64 = 13^2 - 105 = 64  exact: True; total multiplicity 382 = within-row 186 + cross-row 196 (cross-row pairs have horizontal offset s = 8)
  d = 19, s = 16: s^2 = 256 = 19^2 - 105 = 256  exact: True; total multiplicity 354 = within-row 174 + cross-row 180 (cross-row pairs have horizontal offset s = 16)
  d = 53, s = 52: s^2 = 2704 = 53^2 - 105 = 2704  exact: True; total multiplicity 214 = within-row 106 + cross-row 108 (cross-row pairs have horizontal offset s = 52)

cross-checks against the manuscript's prose (line 135):
  separate list sizes: within-row distinct = 105 (105), row+pin distinct = 106 (106)
  rare via 211 - 2*4 = 203  (manuscript's arithmetic; direct count above is authoritative)
  max non-heavy multiplicity = 210
```
