#!/usr/bin/env python3
"""Exact distinct-integer (union) coverage accounting for the A304081
coverage ledger.

The campaign's headline totals are sums of per-segment value counts.
A sum is the cardinality of the covered set only if the segments are
pairwise disjoint. This script computes the exact cardinality of the
union of all covered progressions, following the method prescribed in
the GPT pre-publish review (2026-11-28):

  * every completed progression segment is normalized to modulus
    9,699,690 (a segment of step 510,510 splits into 19 residue
    classes modulo 9,699,690, since 9,699,690 = 19 x 510,510);
  * within each normalized residue class, covered values are
    represented as integer-index intervals (value = residue +
    index * 9,699,690);
  * intervals are sorted and merged per class; the union cardinality
    is the sum of merged interval lengths.

Segments are reconstructed from the shipped primary records only:

  * Mac: plan.txt + data/mac/coverage.log (CHUNK records; chunk j of
    an item covers value indices [j*50000, min(count, (j+1)*50000))
    of the item's progression, exactly as in src/check_coverage.py).
    Distinct chunk records are used (the log has 0 duplicates).
  * VM: data/vm/coverage.log segment lines (processed=[plo,phi),
    values; (phi-plo) == values*modulus is asserted per line).
  * VM item 76 pre-resume segment: item 76 was interrupted mid-item
    and resumed at next_n = 6,643,009,997,314 (recorded in
    data/vm/engine_stdout.log, "resumed: item=76 ..."). Its shipped
    coverage line covers only [resume_point, end); the prefix
    [first_value, resume_point) was tested before the interruption
    (it is included in the checkpoint `tested` counter, reconciled
    below) and the item was then completed, so the prefix is sealed
    coverage whose segment line is missing from the shipped log.
    It is reconstructed here from the item's own coverage line
    (residue, range) plus the resume point.
  * VM item 1393 in-flight segment: the final VM checkpoint
    (data/vm/checkpoint.txt) records item_index 1392 (items 1..1392
    sealed) and next_n = 7,199,227,951,242 inside item 1393.
    vmslice.c processes an item's values in increasing order, so the
    tested in-flight values are exactly the prefix of item 1393's
    progression below next_n. The item's residue is
    next_n mod 9,699,690 = 1,636,962 (next_n is itself the next
    unprocessed value of the class); the count (next_n - first) /
    9,699,690 must be a whole number and must reconcile the
    checkpoint arithmetic (asserted).

Three nested bases are reported:
  logged     = Mac chunk segments + VM log segments
  sealed     = logged + VM item 76 pre-resume segment (completed item)
  checkpoint = sealed + VM item 1393 in-flight prefix
The checkpoint-basis segment sum must equal the combined checkpoint
total 38,908,043,824; (segment sum - union) is the overlap.

Usage: python3 src/union_coverage.py [release_dir]
Deterministic: inputs are hashed (sha256 printed), classes are
processed in sorted order, no randomness, no network.
"""
import hashlib
import os
import re
import sys
from collections import defaultdict

BIG = 9699690          # stage-4 modulus; 9699690 = 19 * 510510
CHUNK = 50000          # Mac chunk size in values (engine --chunk default)


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def first_and_count(mod, res, lo, hi):
    """First value >= lo in the class, and the class count in [lo, hi).
    Mirrors engine.c item_first_val / check_coverage.py load_plan."""
    first = lo + ((res - lo) % mod)
    if first < 8:
        first += ((8 - first + mod - 1) // mod) * mod
    count = (hi - 1 - first) // mod + 1 if first < hi else 0
    return first, count


def load_plan(path):
    items = []
    for line in open(path):
        if line.startswith("ITEM"):
            p = line.split()
            stage, queue, mod, r, lo, hi = (int(p[i]) for i in range(1, 7))
            first, count = first_and_count(mod, r, lo, hi)
            items.append((stage, queue, mod, r, lo, hi, first, count))
    return items


# A segment is (start_value, step, count): the values
# start_value + i*step for i in [0, count).

def mac_segments(base):
    plan = load_plan(os.path.join(base, "plan.txt"))
    chunks = defaultdict(set)
    records = 0
    for line in open(os.path.join(base, "data/mac/coverage.log")):
        p = line.split()
        if len(p) == 3 and p[0] == "CHUNK":
            i = int(p[1].split("=")[1])
            j = int(p[2].split("=")[1])
            chunks[i].add(j)
            records += 1
    segs = []
    full = partial = 0
    for idx, js in chunks.items():
        stage, queue, mod, r, lo, hi, first, count = plan[idx]
        nch = (count + CHUNK - 1) // CHUNK
        if js == set(range(nch)):
            full += 1
        else:
            partial += 1
        for j in sorted(js):
            lo_i = j * CHUNK
            hi_i = min(count, (j + 1) * CHUNK)
            if hi_i > lo_i:
                segs.append((first + lo_i * mod, mod, hi_i - lo_i))
    stats = {"chunk_records": records, "distinct_chunks": sum(len(v) for v in chunks.values()),
             "items_touched": len(chunks), "full_items": full, "partial_items": partial}
    return segs, stats


VM_LINE = re.compile(
    r"item=(\d+)/(\d+) srcline=(\d+) mod=(\d+) residue=(\d+) "
    r"range=\[(\d+),(\d+)\) processed=\[(\d+),(\d+)\) values=(\d+) witness_free=(\d+)")


def vm_log_segments(base):
    segs = []
    lines = []
    for line in open(os.path.join(base, "data/vm/coverage.log")):
        m = VM_LINE.search(line)
        if not m:
            raise AssertionError("unparseable VM coverage line: " + line.strip())
        item, _tot, _src, mod, res, lo, hi, plo, phi, vals, _wf = (int(x) for x in m.groups())
        assert (phi - plo) == vals * mod, "segment length convention violated: " + line.strip()
        assert plo % mod == res % mod, "segment start outside its class: " + line.strip()
        segs.append((plo, mod, vals))
        lines.append({"item": item, "mod": mod, "res": res, "lo": lo, "hi": hi,
                      "plo": plo, "phi": phi, "vals": vals})
    return segs, lines


def vm_reconstructed_segments(base, log_lines):
    """Item 76 pre-resume prefix + item 1393 in-flight prefix."""
    # --- item 76 prefix ---
    stdout = open(os.path.join(base, "data/vm/engine_stdout.log")).read()
    m = re.search(r"resumed: item=76 next_n=(\d+) tested=(\d+)", stdout)
    assert m, "item-76 resume record not found in engine_stdout.log"
    resume_point, tested_at_resume = int(m.group(1)), int(m.group(2))
    line76 = [l for l in log_lines if l["item"] == 76]
    assert len(line76) == 1
    l76 = line76[0]
    assert l76["plo"] == resume_point, "coverage line for item 76 does not start at the resume point"
    first76, full76 = first_and_count(l76["mod"], l76["res"], l76["lo"], l76["hi"])
    assert (resume_point - first76) % l76["mod"] == 0
    pre76 = (resume_point - first76) // l76["mod"]
    assert pre76 + l76["vals"] == full76, "item 76 segments do not add up to the full item"
    seg76 = (first76, l76["mod"], pre76)

    # --- item 1393 in-flight prefix ---
    ckpt = {}
    for line in open(os.path.join(base, "data/vm/checkpoint.txt")):
        p = line.split()
        if len(p) == 2:
            ckpt[p[0]] = int(p[1])
    assert ckpt["item_index"] == 1392 and ckpt["plan_items"] == 5624
    next_n = ckpt["next_n"]
    ranges = {(l["lo"], l["hi"]) for l in log_lines}
    assert len(ranges) == 1, "VM segment ranges are not uniform"
    lo, hi = next(iter(ranges))
    res1393 = next_n % BIG
    assert all(res1393 != l["res"] for l in log_lines), "in-flight class already in the log"
    first1393, _ = first_and_count(BIG, res1393, lo, hi)
    assert (next_n - first1393) % BIG == 0, "next_n is not on the item-1393 progression"
    cnt1393 = (next_n - first1393) // BIG
    seg1393 = (first1393, BIG, cnt1393)

    info = {"item76_resume_point": resume_point, "item76_tested_at_resume": tested_at_resume,
            "item76_pre_values": pre76, "item76_logged_values": l76["vals"],
            "item1393_residue": res1393, "item1393_first": first1393,
            "item1393_in_flight_values": cnt1393, "next_n": next_n,
            "vm_checkpoint_tested": ckpt["tested"]}
    return seg76, seg1393, info


def union_cardinality(segments):
    """Exact |union| of the segments, plus per-class overlap detail."""
    per_class = defaultdict(list)
    for start, step, count in segments:
        assert BIG % step == 0, f"step {step} does not divide {BIG}"
        ratio = BIG // step
        for j in range(ratio):
            if j >= count:
                break
            cnt = (count - 1 - j) // ratio + 1
            base_val = start + j * step
            cls = base_val % BIG
            idx0 = (base_val - cls) // BIG
            per_class[cls].append((idx0, idx0 + cnt))
    total = 0
    overlap_classes = []
    for cls in sorted(per_class):
        ivs = sorted(per_class[cls])
        merged = 0
        raw = 0
        cur_lo, cur_hi = ivs[0]
        for a, b in ivs[1:]:
            raw += b - a
            if a <= cur_hi:
                cur_hi = max(cur_hi, b)
            else:
                merged += cur_hi - cur_lo
                cur_lo, cur_hi = a, b
        raw += ivs[0][1] - ivs[0][0]
        merged += cur_hi - cur_lo
        total += merged
        if raw > merged:
            overlap_classes.append((cls, raw - merged))
    return total, overlap_classes


def seg_sum(segments):
    return sum(c for _, _, c in segments)


def main():
    base = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    inputs = ["plan.txt", "data/mac/coverage.log", "data/mac/checkpoint.txt",
              "data/vm/coverage.log", "data/vm/checkpoint.txt", "data/vm/engine_stdout.log"]
    print("== inputs (sha256) ==")
    for rel in inputs:
        print(f"  {rel}: {sha256(os.path.join(base, rel))}")

    mac_segs, mac_stats = mac_segments(base)
    vm_segs, vm_lines = vm_log_segments(base)
    seg76, seg1393, info = vm_reconstructed_segments(base, vm_lines)

    mac_ck = {}
    for line in open(os.path.join(base, "data/mac/checkpoint.txt")):
        p = line.replace("=", " ").split()
        if len(p) >= 2 and p[0] == "tested":
            mac_ck["tested"] = int(p[1])

    print("\n== segment sums ==")
    print(f"  Mac chunk segments: {len(mac_segs)} segments, {seg_sum(mac_segs):,} values "
          f"(checkpoint tested: {mac_ck['tested']:,}; chunk records {mac_stats['chunk_records']}, "
          f"distinct {mac_stats['distinct_chunks']}; items touched {mac_stats['items_touched']} "
          f"= {mac_stats['full_items']} full + {mac_stats['partial_items']} partial)")
    assert seg_sum(mac_segs) == mac_ck["tested"], "Mac segment sum != Mac checkpoint tested"
    print(f"  VM log segments:    {len(vm_segs)} segments, {seg_sum(vm_segs):,} values "
          f"over {len({l['item'] for l in vm_lines})} distinct items")
    print(f"  VM item 76 prefix (reconstructed, sealed item): {seg76[2]:,} values "
          f"[{seg76[0]}, {info['item76_resume_point']}) residue {vm_lines[[l['item'] for l in vm_lines].index(76)]['res']}")
    print(f"  VM item 1393 in-flight prefix (reconstructed, unsealed): {seg1393[2]:,} values "
          f"[{seg1393[0]}, {info['next_n']}) residue {info['item1393_residue']}")
    recon = seg_sum(vm_segs) + seg76[2] + seg1393[2]
    print(f"  VM reconciliation: log {seg_sum(vm_segs):,} + item76 prefix {seg76[2]:,} "
          f"+ item1393 in-flight {seg1393[2]:,} = {recon:,} "
          f"(checkpoint tested: {info['vm_checkpoint_tested']:,})")
    assert recon == info["vm_checkpoint_tested"], "VM checkpoint reconciliation FAILED"

    bases = [
        ("logged", mac_segs + vm_segs),
        ("sealed", mac_segs + vm_segs + [seg76]),
        ("checkpoint", mac_segs + vm_segs + [seg76, seg1393]),
    ]
    print("\n== union cardinality (normalized to modulus 9,699,690) ==")
    results = {}
    for name, segs in bases:
        u, oc = union_cardinality(segs)
        results[name] = u
        print(f"  {name:>10}: segment sum {seg_sum(segs):,}  union {u:,}  "
              f"overlap {seg_sum(segs) - u:,}")
        for cls, ov in oc:
            print(f"             overlap in class {cls} mod {BIG}: {ov:,} values counted more than once")
    combined_ck = mac_ck["tested"] + info["vm_checkpoint_tested"]
    print(f"\n  combined checkpoint total: {combined_ck:,}")
    assert seg_sum(bases[2][1]) == combined_ck == 38908043824
    if results["checkpoint"] == combined_ck:
        print("  DISTINCTNESS CERTIFIED: the union on the checkpoint basis equals the "
              "checkpoint total; every counted value is a distinct integer.")
    else:
        print(f"  DISTINCTNESS NOT FULL: union is {combined_ck - results['checkpoint']:,} "
              "below the checkpoint total.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
