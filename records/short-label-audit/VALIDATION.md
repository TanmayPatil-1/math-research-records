# Can the tool identify an extra label?

[ENGINEERING_ONLY] **32,728 of 32,728 one-extra-entry tests passed.** Both original lists were recovered in order for every possible distinct extra token. Each exported proof passed a second implementation of the checker.

[Open the offline auditor](toolkit/audit.html) · [Try the decoder](toolkit/demo.html) · [Instructions](toolkit/README.md) · [Run log](logs/repair-stress.txt)

## What was tested

Each reference has 20 valid seven-character tokens. The alphabet `0123` gives 16,384 possible tokens. For each reference there are exactly 16,364 distinct choices outside it. The test inserts each outside token once. It cycles through the 21 insertion positions to vary the order. It does not test all positions for each token.

| Reference | Distinct cases | Original recovered | Proofs passed | Fewest original entries in conflict with the extra one |
| --- | ---: | ---: | ---: | ---: |
| [Yeung](toolkit/published.json) | 16,364 | 16,364 | 16,364 | 3 |
| [Second example](toolkit/second.json) | 16,364 | 16,364 | 16,364 | 3 |

Each added token was too close to at least three originals. Removing just one original therefore leaves conflicts. Deleting the extra entry restores the original valid list. It is the unique one-deletion repair for each test. Unrelated inputs may have several optimal subsets. These results concern a stray **entry** in a list. The [decoder](toolkit/demo.html) addresses the different problem of edits **within** a reading.

## Replay

Run from the folder containing this file. Use Python 3.11 or later, Node.js 22 or later, and the standard libraries. The test is offline. It streams the certificates to Python. No separate collection of test inputs is required.

```sh
python3 -IB validation/check.py
```

The [JavaScript driver](validation/stress.cjs) loads the actual logic from `audit.html`, tests all 210 pairs per list, computes a largest valid subset and sends each certificate to the [Python driver](validation/check.py). Python regenerates the input in lexicographic order, checks the conflict count by deletion and substitution, then uses [verify_repair.py](toolkit/verify_repair.py) to verify the lower and upper bounds against that list. It caches repeated word-pair calculations. The saved run took 66.589 seconds wall time and 98.452 seconds of total subprocess CPU time. Timings vary.

The two books are structured examples, with the first from [Abraham Yeung](https://abrahamyeung.com/edit-codes/codes/edit4_n7_d5_size20.txt). No frequency model for actual mistakes was assumed. This test provides no accuracy estimate for arbitrary data, scanners or laboratory systems. It leaves the unrestricted coding problem open.

Inspect `VALIDATION-SHA256SUMS` to check the files. `python3 -IB validation/pack.py` rebuilds this extended ZIP in an extracted copy. User-directed, AI-assisted work.
