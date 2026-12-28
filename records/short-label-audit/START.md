# Check short labels offline

1. Open [toolkit/audit.html](toolkit/audit.html) in a browser and choose **Repair a list · 28**.
2. Select **Find a largest subset**. Save the original list and proof to the same directory.
3. Run the independent checker below with Python 3.11 or newer from the directory containing this file. Adjust the paths if the files went to your Downloads directory.

```sh
python3 -IB toolkit/verify_repair.py original.json repair.json
```

To verify the included example without saving any files, run

```sh
python3 -IB toolkit/verify_repair.py toolkit/damaged.json toolkit/repair-example.json
```

Expect 20 labels kept and eight removed. A resource limit can prevent a proof for a hard list. The tool reports this when it happens.

[Decoder](toolkit/demo.html) · [Full instructions](toolkit/README.md) · [Evidence](VALIDATION.md) · [Sources and licensing](NOTICE.md)
