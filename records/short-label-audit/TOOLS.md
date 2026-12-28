# Check and repair short labels offline

[ENGINEERING_ONLY] Open [the auditor](toolkit/audit.html) in a web browser. Choose **Repair a list · 28** and **Find a largest subset**. The program picks 20 valid labels, identifies eight deletions and can save a proof. Try [the decoder](toolkit/demo.html) to see why a third error can produce a plausible but incorrect label. Both pages work without installation or a network connection.

A token has seven characters from a four-symbol alphabet. Distances count unit insertions, deletions and substitutions. This is an abstract error model. The results do not establish scanner, laboratory or production performance.

## Verify the included example

Run from the folder containing this file. Python 3.11 or later with the standard library is sufficient.

```sh
python3 -IB toolkit/verify_repair.py toolkit/damaged.json toolkit/repair-example.json
```

Expected values are `maximum_kept = 20` and `minimum_removals = 8`. For an independent check of a downloaded repair, use your original ordered list and the proof as the two arguments. For a quick integrity check of this archive on Linux, use `sha256sum -c TOOLS-SHA256SUMS`.

[Instructions and tests](toolkit/README.md) · [Published example](https://abrahamyeung.com/edit-codes/codes/edit4_n7_d5_size20.txt)

User-directed, AI-assisted work. This package includes the utilities and examples. The separate Macedon 03 review archive contains the mathematical arguments used by the optional 21-word search filters.
