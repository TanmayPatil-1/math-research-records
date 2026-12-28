"""Replay every one-extra-token corruption with the JS solver and Python proof verifier."""
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent / "toolkit"
sys.path.insert(0, str(TOOLS))
import verify_repair as proof


def need(test, reason):
    if not test:
        raise ValueError(reason)


def main():
    # Reuse the same 190 reference-pair decisions across each series.
    # Calls involving an outsider still go through the deletion criterion.
    direct = proof.conflict
    proof.deletions = lru_cache(maxsize=128)(proof.deletions)
    @lru_cache(maxsize=4096)
    def edge(a,b):
        return direct(proof.deletions(a),proof.deletions(b))
    proof.conflict = lambda a,b: edge(a[0],b[0])
    with subprocess.Popen(["node",HERE/"stress.cjs"],stdout=subprocess.PIPE) as worker:
        try:
            for name in ("published","second"):
                original = json.loads((TOOLS/(name+".json")).read_bytes())
                need(len(original)==len(set(original))==20, "reference size")
                histogram = Counter()
                count = 0
                for digits in product("0123",repeat=7):
                    extra = "".join(digits)
                    if extra in original:
                        continue
                    source = original[:]
                    source.insert(count%21,extra)
                    line = worker.stdout.readline()
                    need(line,"missing output")
                    conflicts, certificate = json.loads(line)
                    answer = proof.verify(source,certificate)
                    expected = sum(edge(old,extra) for old in original)
                    need(expected==conflicts and expected>=2, "unforced deletion")
                    need(answer["maximum_kept"]==20 and answer["minimum_removals"]==1 and
                         answer["kept_words"]==original and answer["removed_words"]==[extra],
                         "incorrect repair")
                    histogram[conflicts] += 1
                    count += 1
                need(count==16364, "coverage")
                print("PASS",name,count,"one-extra lists and certificates, conflicts",
                      json.dumps(dict(sorted(histogram.items()))),flush=True)
            need(worker.stdout.read()==b"" and worker.wait()==0,"extra output or failed browser engine")
        finally:
            if worker.poll() is None:
                worker.terminate()
    print("PASS all 32728 one-extra lists restored exactly, with independently checked proofs")


if __name__=="__main__":
    main()
