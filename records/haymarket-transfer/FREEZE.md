# Release inventory · 1 January 2027

**Data provided by MassDOT.** [Terms and credits](NOTICE.md). [SHA256SUMS](SHA256SUMS) covers every other file in this directory, including the Lean sources and the browser viewer.

The original [21 December 2026 schedule](https://cdn.mbtace.com/archive/20261221.zip) contains 25,129,746 bytes. Its SHA-256 digest is `a21264e080294e9515cc8ef5a1953a3534eec7c5cae65d8843ea6f27c379efde`. Only the [station extract](source/haymarket.json) is bundled. The historical service date is 28 December 2026. All outage scenarios are hypothetical.

| Material | What it records |
|---|---|
| [Extraction](project.py) | Selection and row numbering for seven source tables |
| [Translation](snapshot.py) | Graph and facility-time checks before Lean compilation |
| [Formal proofs](proof/Outages.lean) and [kernel replay](proof/checked.txt) | Four ordered transfers for arbitrary closures on the encoded network |
| [Expected results](expected.csv), [checker](check.py) and [tests](test_check.py) | Four transfers under 64 closure sets, including disconnected cases |
| [Viewer](Haymarket.html), [template](viewer.template), [builder](build.py) and [browser tests](test-viewer.cjs) | A self-contained demonstration with CSV export |

[Reproduction instructions](VERIFICATION.md) distinguish the archived input, computed results and formally proved statements.
