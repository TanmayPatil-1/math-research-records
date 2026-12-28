# Check a list, remove conflicts and recover damaged tokens

[ENGINEERING_ONLY] Use these tools for seven-character labels over four symbols. They run entirely on your computer. The examples concern digital strings. They assume unit-cost substitutions, insertions and deletions.

## Start with a flawed list

Open [audit.html](audit.html) in a modern browser with JavaScript enabled. Choose **Repair a list · 28**, then **Find a largest subset**. The list consists of 20 published tokens and eight added test entries. The tool keeps 20. Eight disjoint pairs conflict, so removing fewer than eight entries cannot work. The [short proof](repair-example.json) lists the pairs and the surviving indices. Other subsets may tie.

For your own list, paste 2–128 distinct tokens, separated by spaces or lines, or use a JSON array of strings. Enter four distinct ASCII letters or digits as the alphabet. Select **Check all pairs** to inspect the closest alignments and the distance histogram. The **hidden conflict** example has seven different positions but costs only two edits. A shift explains the discrepancy. **Save JSON** exports the original audit. If the list fails, the repair controls export a certificate, the original list and a largest compatible subset. All exports contain the relevant input words. The page shows token numbers starting at one. JSON indices start at zero.

### Check someone else’s report

Use Python 3.11 or later, with only its standard library. Run commands from the folder containing `toolkit/`, substituting the paths of the downloaded files. A source file is an array of strings in the same order. Supply your own trusted copy when checking identity. A report alone only establishes internal consistency.

```sh
python3 -IB toolkit/verify_report.py codebook-audit.json --source original.json --alphabet 0123
python3 -IB toolkit/verify_repair.py original.json repair.json
python3 -IB toolkit/verify_repair.py original.json repair.json --extract > recovered.json
```

`verify_report.py` recomputes every field using two distance calculations and rejects missing keys, changed pair data and duplicate JSON fields. A reproducible failing audit returns 1. An invalid or altered report returns 2. Add `--require-target` to require 21 or more valid entries for exit 0. `verify_repair.py` returns 0 for a correct proof and 2 on a rejected certificate. The two checks can succeed independently. For example, the 28-entry list fails its audit and has a valid repair. For a custom alphabet, pass it to the verifier with `--alphabet`.

### Find a smallest deletion set in a terminal

```sh
python3 -IB toolkit/repair.py toolkit/damaged.json > proof.json
python3 -IB toolkit/verify_repair.py toolkit/damaged.json proof.json
python3 -IB toolkit/verify_repair.py toolkit/damaged.json proof.json --extract > kept.json
python3 -IB toolkit/codebook.py audit kept.json
```

The solver only deletes entries. It never invents replacements. Its input can contain 1–128 tokens. It starts from greedy valid subsets and proves an upper bound by branching. At each split the specified token is either included, eliminating all its conflicts, or excluded. A leaf either has too few options to improve the best result or partitions them into groups with pairwise conflicts inside each group. Each group can supply at most one token. The verifier checks the surviving set and every branch independently. It tests possible conflicts by deleting zero, one or two symbols on each side and allowing at most four, two or zero substitutions respectively. The proof applies only to the supplied list.

The page and program stop after 20,000 search nodes by default. On a hard list the program exits 3 without a certificate. The page reports the limit and withholds downloads of repair results. The CLI accepts `--nodes` up to 100,000. A resource limit never certifies optimality.

## Recover a damaged token

Imagine twenty bins with seven-character labels. A scanner drops a digit and misreads another. Can we still tell which bin it meant?

Open [demo.html](demo.html) locally in a browser. Choose **One deletion** or **Two insertions** and compare the highlighted positions. **Three edits** shows how an apparently successful correction can point to the wrong bin. The page has no network dependencies and does not store inputs. The bin example illustrates the error model. We have no measurements from a physical scanner.

The examples use four characters, `0`, `1`, `2` and `3`. Every pair of valid tokens is at least five edits apart. An insertion, deletion or substitution costs one. If two tokens could both explain a reading with at most two edits, they would be at most four edits apart by the triangle inequality. This guarantees a unique correction when the model holds. An adjacent transposition is not a single operation in this model.

## Use the command line

Run the examples from the directory containing `toolkit/` with Python 3.11 or later. The Python files use only the standard library.

```sh
python3 -IB toolkit/codebook.py audit toolkit/published.json
python3 -IB toolkit/codebook.py decode toolkit/published.json 0003332 003332 013332
python3 -IB toolkit/codebook.py additions toolkit/published.json
python3 -IB toolkit/codebook.py screen toolkit/branch.json
python3 -IB toolkit/region.py toolkit/published.json
```

A codebook is a UTF-8 JSON array of distinct strings. Each string must have seven characters. Use `--alphabet WXYZ` to give a different ordered alphabet of four distinct ASCII letters or digits. Strings are case sensitive and leading zeros matter. All indices start at zero.

| Action | What it checks | Result for the examples |
| --- | --- | --- |
| `audit` | Pair distances by a dynamic program and a separate alignment search. Displays conflicts, distance counts and structure. | All 190 pairs pass. The minimum distance is five. The set has 20 entries. |
| `decode` | A precomputed index of all strings within two edits. Rejects a codebook with a close pair. | All three inputs above decode to `0003332` at distances zero, one and two. |
| `additions` | All 16,384 possible tokens against the supplied set. | The empty list means no single word can be added. Substituting several words is a separate question. |
| `screen` | Can a partial solution reach 21 words under the checked restrictions? | The 19 fixed words in the example overlap a nonidentity image in 18 words. This rules out reaching 21. |
| `region.py` | Which additive coset modulo four contains the supplied pool in its current labeling? | The published example generates a 512-word coset in family 2. |

An audit with conflicts and a decode with any `outside` result exit with status 1. Invalid inputs exit with 2. Other completed requests exit with 0, including a branch whose returned status is `prune`. A valid audit on fewer than 21 words does not meet the research target. Check `meets_21_target` explicitly.

### What happens after three errors?

Starting from `0003332`, three substitutions can give `0000012`. That reading is just two substitutions away from `0110012`. The decoder will output the latter. It reports `outside` only when no codeword is within two edits, for example on `10332` in the published set. Do not treat the returned distance as the actual number of errors introduced by the sender or device.

## Screen a branch of the 21-word search

Pass an object such as `{"core":["0003332"],"pool":["0031211","0110012"]}`. The core is mandatory. A supplied pool lists **all** remaining options for this branch and must be disjoint from the core. Omitting it leaves the remaining words unrestricted. An empty pool allows no additions.

- `valid_21` requires a full 21-word core and both distance checks.
- `prune` with `scope` equal to `all_words` rules out completing the fixed core even if any word can be used.
- `prune` with `scope` equal to `supplied_pool` applies only to the given choices. The example with one fixed token and two options is too small.
- `undecided` means the rules did not settle the branch. It is never evidence that a completion exists.

The checker first tests direct conflicts. It then tests overlap under alphabet permutations and reversal, binary and four-element field dimensions, retention of words from the two example families and small subgroups modulo four. For a pool it removes options conflicting with the core before checking the available size and structure. It can use the fact that if only 14 chosen words can come from outside a reference, then at least seven of the 21 must come from it. The proof (`replace/README.md` in the full archive) excludes this. A second rule rejects 15 fixed or forced insertion children (`insert/README.md` in the full archive) of the given 30-word parent set or one of its images. The pool test also rejects confinement to an additive coset of size at most 512 (`group9/README.md` in the full archive).

The `audit` command also reports bases, origins and label choices for the structural computations. Interpret digits in the order given by `--alphabet`. Binary arithmetic uses two bits per symbol. The four-element field uses `0,1,z,1+z` with `z²=z+1`. A symbol permutation consists of a field translation, a nonzero scaling and possibly squaring. Testing 64 conjugation choices suffices, since squaring all coordinates preserves rank. In the modulo-four computation a translation fixes the origin and negation identifies opposite labelings. Three choices per position remain, for 2,187 combinations.

### Inspect an entire 512-word region

```sh
python3 -IB toolkit/region.py --make-pool 2 > pool.json
python3 -IB toolkit/region.py pool.json
```

This diagnostic uses the input alphabet as the residues modulo four. It computes the subgroup generated by differences from the first word, stopping once its order exceeds 512. For an eligible 512-word coset, it returns a family number, an order in which to read the original positions, and one four-digit table for each output position. A table of `0321` sends the four input symbols in order to `0,3,2,1`. The program tests the resulting transformation on **the entire coset** before reporting a match. A result for a pool only restricts searches inside that pool or its reported coset. Changing the alphabet independently in different positions may change edit distances, so only results proved for every labeling are applied. See the family proof (`group9/README.md` in the full archive).

## Reproduce the checks

```sh
python3 -IB toolkit/test_repair.py
python3 -IB toolkit/test_codebook.py
python3 -IB toolkit/test_region.py
python3 -IB toolkit/verify_decoder.py
node toolkit/test_demo.cjs
python3 -IB toolkit/test_report.py
node toolkit/test_metric.cjs
```

The final three commands require Node.js 22 or newer. The tests execute the scripts embedded in the HTML with a simulated document. They check controls and downloads, without assessing browser rendering. The report test runs `test_audit.cjs` and checks six exported repair proofs with Python. In the full review package it additionally tests all 202 insertion-study examples. The repair tests compare optimal sizes with literal subset enumeration on 104 small lists and exercise malformed proofs, resource limits and a 128-entry list.

The metric test compares the two JavaScript routines on all 16,384 right-hand words for each of 715 representative left-hand words. Renaming letters in order of first occurrence on the left also permutes the complete right-hand list. Multiplying each row by the number of ways to choose its distinct letters accounts for all 268,435,456 ordered pairs with 11,714,560 direct comparisons. The same distance rule is used in the auditor and repair step.

The [Python replay](verify_decoder.py) independently computes all possible readings with a prefix tree and dynamic programming. Lengths outside five through nine require more than two edits by length alone. The [recorded results](verification.txt) cover all 349,184 in-range inputs **per book**. The JavaScript check recomputes the complete output digest for each book.

| Example | Exact | One edit | Two edits | Outside | Disagreements |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Yeung](published.json) | 20 | 1,012 | 21,376 | 326,776 | 0 |
| [Second symmetric set](second.json) | 20 | 1,016 | 21,632 | 326,516 | 0 |

These counts describe distinct strings. They do not measure real-world accuracy. Both books use 20 tokens. Neither proves 20 is optimal without further restrictions.

The first example is [Abraham Yeung's published code](https://abrahamyeung.com/edit-codes/codes/edit4_n7_d5_size20.txt). The second was recovered by a local search. Both symmetry classes were previously described on the public problem board. User-directed, AI-assisted work. The complete review archive includes `REVIEW.md` with the underlying proofs. The smaller tools archive omits the research directories. The audit, repair and decode operations do not depend on those research results.
