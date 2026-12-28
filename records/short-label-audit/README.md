# Macedon Short Label Checker

[Try the checker](https://macedon-labels.shimmeringdahlia6.chatgpt.site/) · [Decode a reading](https://macedon-labels.shimmeringdahlia6.chatgpt.site/decoder) · [Download the offline toolkit](https://macedon-labels.shimmeringdahlia6.chatgpt.site/macedon-labels.zip) · [Report a problem](https://github.com/TanmayPatil-1/math-research-records/issues)

**Which label was read as `123012`?** It could be `0123012` with its first digit missing or `1230123` with its last digit missing. All seven positions differ between the originals. One deletion is enough to make them ambiguous.

The checker tests lists of 2–128 distinct seven-character labels over four symbols. It shows the closest pair and its alignment. If a list fails, the checker can find a largest safe subset and export a proof that removing fewer labels would leave a conflict. It runs locally in the browser. Exports contain the original data, so use synthetic examples for public bug reports.

## Try a repair

1. Open the [checker](https://macedon-labels.shimmeringdahlia6.chatgpt.site/) and choose **Repair a list · 28**.
2. Choose **Find a largest subset**. The tool keeps 20 labels. Eight disjoint conflicting pairs show why every repair must drop at least eight.
3. To check the saved example yourself, extract the [ZIP](https://macedon-labels.shimmeringdahlia6.chatgpt.site/macedon-labels.zip) and run this in the folder containing `toolkit/` with Python 3.11 or newer.

```sh
python3 -IB toolkit/verify_repair.py toolkit/damaged.json toolkit/repair-example.json
```

Expect `maximum_kept = 20` and `minimum_removals = 8`. The [Python checker](toolkit/verify_repair.py) needs only the standard library. For your own list, save both the original and the proof. The search can stop at a resource limit on harder lists. In that case the page withholds the repair certificate.

## What the evidence covers

| Question | Result | Reproduce it |
| --- | --- | --- |
| Can an extra entry be identified? | Every possible distinct extra label was removed correctly for each of two reference lists. All 32,728 proofs passed. | [Test protocol](VALIDATION.md) |
| How do two fixed decoders behave? | Two implementations agreed on all 349,184 readings of lengths 5–9 for each reference. | [Decoder checks](toolkit/README.md#reproduce-the-checks) |
| Could a 21-label solution reuse most of either reference? | It could keep at most six labels from either reference, also after a common symbol permutation or reversal. | [Computational argument and source](replacement/replace/README.md) |

The first two rows test software using synthetic strings. The last bounds overlap with specific examples. Whether 21 labels exist in the unrestricted problem remains open in this work. None of the tests measures performance on physical devices.

[Full instructions](toolkit/README.md) · [Claim boundaries](NOTE.md) · [Verification](VERIFICATION.md) · [Frozen files](FREEZE.md) · [Attribution and licenses](NOTICE.md)

Tanmay Patil directed the project. OpenAI Codex generated the code, computations and documentation. The first reference is [Abraham Yeung’s published example](https://abrahamyeung.com/edit-codes/codes/edit4_n7_d5_size20.txt). Independent human review is welcome.
