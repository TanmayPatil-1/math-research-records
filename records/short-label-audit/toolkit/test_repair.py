"""Compare the subset solver and independent proof checker with literal subsets."""
import copy
from itertools import combinations
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from codebook import distance, packed, strict_json
from repair import Limit, solve
from verify_repair import conflict, deletions, verify


def brute(words):
    bad = [(1 << i) | (1 << j) for i, j in combinations(range(len(words)), 2)
           if distance(words[i], words[j]) < 5]
    return max(mask.bit_count() for mask in range(1 << len(words))
               if all(mask & pair != pair for pair in bad))


def sample(rng, n):
    return [packed(i) for i in rng.sample(range(16384), n)]


class Tests(unittest.TestCase):
    def test_fixture(self):
        damaged = strict_json(HERE/"damaged.json")
        cert = strict_json(HERE/"repair-example.json")
        self.assertEqual(cert, solve(damaged))
        result = verify(damaged, cert)
        self.assertEqual(result["minimum_removals"], 8)
        self.assertEqual(result["kept_words"], strict_json(HERE/"published.json"))
        self.assertEqual(sum(len(g)==2 for g in cert["proof"]["groups"]), 8)
        with self.assertRaises(ValueError):
            verify(damaged[::-1], cert)
        for key, value in (("nodes", True), ("kept_indices", [True]), ("minimum_removals", 8.0),
                           ("proof", None), ("removed_indices", []), ("format", "v2")):
            with self.assertRaises(ValueError):
                verify(damaged, {**cert, key: value})
        for mode in ("missing", "duplicated", "false_edge", "overlap"):
            broken = copy.deepcopy(cert)
            groups = broken["proof"]["groups"]
            if mode == "missing":
                groups.pop()
            elif mode == "duplicated":
                groups[-1] *= 2
            elif mode == "false_edge":
                groups[0] = [0, 6]
            else:
                groups[1] = groups[0]
            with self.assertRaises(ValueError):
                verify(damaged, broken)

    def test_direct_subsets(self):
        rng = random.Random(243162)
        branches = 0
        for n in range(1, 14):
            for _ in range(8):
                words = sample(rng, n)
                cert = solve(words)
                answer = verify(words, cert)
                self.assertEqual(answer["maximum_kept"], brute(words))
                branches += int(cert["nodes"] > 1)
        self.assertGreater(branches, 0)

    def test_limit_and_both_branches(self):
        words = sample(random.Random(971), 64)
        with self.assertRaises(Limit):
            solve(words, limit=1)
        cert = solve(words)
        self.assertGreater(cert["nodes"], 1)
        verify(words, cert)
        for key in ("take", "skip", "pivot"):
            broken = copy.deepcopy(cert)
            del broken["proof"][key]
            with self.assertRaises(ValueError):
                verify(words, broken)
        broken = copy.deepcopy(cert)
        broken["proof"]["pivot"] = False
        with self.assertRaises(ValueError):
            verify(words, broken)

    def test_largest_input(self):
        words = sample(random.Random(21405), 128)
        cert = solve(words)
        result = verify(words, cert)
        self.assertEqual(result["input_size"], 128)
        for i, j in combinations(range(128), 2):
            self.assertEqual(distance(words[i], words[j]) < 5,
                             conflict(deletions(words[i]), deletions(words[j])))

    def test_custom_and_invalid(self):
        words = ["abcdabc", "bcdabcd"]
        cert = solve(words, "abcd")
        self.assertEqual(verify(words, cert, "abcd")["minimum_removals"], 1)
        with self.assertRaises(ValueError):
            verify(words, cert, "dcba")
        for bad in ([], ["0000000"]*2, ["0000044"], ["000000"], [packed(i) for i in range(129)]):
            with self.assertRaises(ValueError):
                solve(bad)
        for limit in (0, 100001, True):
            with self.assertRaises(ValueError):
                solve(["0000000"], limit=limit)

    def test_command_line(self):
        def call(script, *args, code=0):
            result = subprocess.run([sys.executable, "-IB", HERE/script, *args],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, code, msg=result.stderr)
            return json.loads(result.stdout) if code == 0 else result.stdout
        path, cert = HERE/"damaged.json", HERE/"repair-example.json"
        self.assertEqual(call("repair.py", path), strict_json(cert))
        self.assertEqual(call("verify_repair.py", path, cert, "--extract"),
                         strict_json(HERE/"published.json"))
        self.assertEqual(call("verify_repair.py", HERE/"second.json", cert, code=2), "")


if __name__ == "__main__":
    unittest.main(verbosity=2)
