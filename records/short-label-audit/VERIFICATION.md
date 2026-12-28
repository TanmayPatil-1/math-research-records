# How to check the evidence

Start in `records/short-label-audit` in a checkout. Use Python 3.11 or newer. JavaScript tests also require Node.js 22 or newer. No third-party Python or npm packages are needed. The [public ZIP](https://macedon-labels.shimmeringdahlia6.chatgpt.site/macedon-labels.zip) contains the checker and its test suite. The separate overlap study is in the GitHub checkout.

## Check one exported proof

```sh
python3 -IB toolkit/verify_repair.py toolkit/damaged.json toolkit/repair-example.json
```

Expect 20 kept, eight removed. To check your own proof, substitute your original list and downloaded certificate, in that order. Preserve the order of the labels. Use a trusted original for an independent check. Both downloads include the actual labels.

## Check the software

| Command | Scope |
| --- | --- |
| `python3 -IB toolkit/test_repair.py` | Small cases against literal subset enumeration, malformed proofs and resource limits |
| `python3 -IB toolkit/test_report.py` | JavaScript exports, Python replay and altered inputs |
| `python3 -IB toolkit/verify_decoder.py` | Compare the decoder to a prefix-tree computation on both reference lists |
| `node toolkit/test_demo.cjs` | Compare the decoder in the HTML to the expected outputs, including ambiguous-looking readings outside the correction guarantee |
| `node toolkit/test_metric.cjs` | Compare two distance algorithms using 715 representative left arguments and all 16,384 right arguments |
| `python3 -IB validation/check.py` | Try every distinct extra label once per list and verify every repair certificate |

[Saved tool checks](logs/tools-clean.txt) · [Stress test](logs/repair-stress.txt) · [Test design](VALIDATION.md) · [Additional commands](toolkit/README.md#reproduce-the-checks)

JavaScript tests run the embedded code with a simulated document. They do not test rendering on particular devices. Two tools can agree and still share a mistaken assumption. These checks give no estimate of how often real readings contain specific edits.

## Check the overlap study

```sh
cd replacement
python3 -IB replace/check.py
```

The audit checks the integrity of the saved evidence, the reference sets, symmetry counts and candidate pool totals. It reads the recorded branch results. For a new traversal use the [C++20 replay instructions](replacement/replace/README.md#replay). The primary scripts use a locally cached container image by ID. The alternative implementation can run with `sh replace/crosscheck.sh` using a native GNU C++20 compiler. It recompiles both alternative enumerations and compares their output to the transcripts. These longer checks can take several minutes.

The [proof](replacement/replace/README.md#proof) explains the common reduction. Neither implementation is a formal proof in a proof assistant.
