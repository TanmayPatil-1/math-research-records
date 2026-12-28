# Release of 28 December 2026

[Archive index](README.md) · [Verification instructions](VERIFICATION.md)

The [record manifest](SHA256SUMS) covers every file in this directory at release except itself. On Linux, from this directory, run `sha256sum -c SHA256SUMS`. Nested manifests preserve the scopes of the original tools, validation package and replacement study. The repository manifest also lists the record manifest.

## Offline checker

[macedon-labels.zip](https://macedon-labels.shimmeringdahlia6.chatgpt.site/macedon-labels.zip) contains 38 files under `macedon-labels/`, including licenses, [the quick start](START.md) and the source used for the core browser calculations. The hosted pages have separate navigation and styling.

```text
fa5cb4f1d4fe35fb5c8f7a21967d24fb929116a9df3239ca7dece1ea40484d60  macedon-labels.zip
```

Run `python3 -IB public_zip.py` from a clean working directory with this script available, or pass the path to the script from that directory. It creates the ZIP in the current directory and checks the member bytes against the sources. The release used Python 3.12.14 with zlib 1.3.2. Other compression libraries may produce different ZIP bytes even for the same members.

## Overlap study

The [replacement folder](replacement/REPLACE.md) includes its own [manifest](replacement/REPLACE-SHA256SUMS). It is separate from the offline checker. Its original 22-file archive had this digest.

```text
04dcd8af23bf2dfdffed10f221c99ac7419770f3a19ae7a26cc233460157dbcd  Macedon-03-replacement.zip
```

These digests can detect changes to files. They provide no mathematical certification or external review. The source and credit terms are in [NOTICE.md](NOTICE.md).
