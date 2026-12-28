"""Regression tests on public and synthetic tokens, including negative cases."""
import itertools
import json
from pathlib import Path
import random
import subprocess
import sys
import unittest
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import codebook as c

PUBLIC = c.strict_json(HERE/"published.json")
OTHER = c.strict_json(HERE/"second.json")
FIVE = ["0030333","0100011","0201123","0222002","0331201","1011100","1102303","1121222","1333113","2000220","2212111","2231030","2322233","3002132","3111331","3132210","3233322"]


def ref_times(a, b):
    return ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))[a][b]


def ref_rank(words, mask):
    """Full matrix row reduction from the left, using a multiplication table."""
    rows = [[int(a)^int(b) for a, b in zip(w, words[0])] for w in words[1:]]
    for row in rows:
        for j, v in enumerate(row):
            if (mask >> j) & 1:
                row[j] = ref_times(v, v)
    rank = 0
    for col in range(7):
        idx = next((i for i in range(rank,len(rows)) if rows[i][col]), None)
        if idx is None:
            continue
        rows[idx], rows[rank] = rows[rank], rows[idx]
        v = rows[rank][col]
        inv = ref_times(v,v)
        row = [ref_times(inv, x) for x in rows[rank]]
        for i in range(rank + 1, len(rows)):
            val = rows[i][col]
            rows[i] = [x^ref_times(val,y) for x,y in zip(rows[i],row)]
        rank += 1
    return rank


class Tests(unittest.TestCase):
    def test_inputs(self):
        for bad in (PUBLIC + PUBLIC[:1], ["000333"], ["0003334"], [1000000],
                    ["0003332 "], [], None, {"values": PUBLIC}):
            with self.assertRaises(ValueError):
                c.audit(bad)
        for bad in ("0012", "ABC", "01234", "a²34", "012 "):
            with self.assertRaises(ValueError):
                c.alphabet(bad)

    def test_two_methods(self):
        samples = ["", "0", "001", "1234", "22", "1231231", "11332120"]
        for a, b in itertools.product(samples, repeat=2):
            self.assertEqual(c.distance(a, b), c.alignments(a, b))
        self.assertEqual(c.distance("0123012", "1230123"), 2)
        report = c.audit(["0123012", "1230123"])
        self.assertEqual(report["conflicts"], [[0,1,2]])
        self.assertFalse(report["valid"])
        self.assertFalse(c.audit(PUBLIC)["meets_21_target"])

    def test_symbols(self):
        enc = str.maketrans("0123", "WXYZ")
        words = [w.translate(enc) for w in PUBLIC]
        self.assertEqual(c.audit(words,"WXYZ")["histogram"], {5:144,6:26,7:20})
        self.assertEqual(c.Decoder(words,"WXYZ").decode("WWZZZY")["word"], "WWWZZZY")

    def test_decoder(self):
        reader = c.Decoder(PUBLIC)
        self.assertEqual(len(reader.table), 22408)
        for received, d in (("0003332",0),("003332",1),("000333211",2),
                            ("013332",2),("1112223",0)):
            self.assertEqual(reader.decode(received)["edits"],d)
        for s in ("10332","", "0003332000"):
            self.assertEqual(reader.decode(s)["status"], "outside")
        with self.assertRaises(ValueError):
            reader.decode("000 332")
        with self.assertRaises(ValueError):
            c.Decoder(["0003332","0003331"])

    def test_limit_of_two_edit_guarantee(self):
        # An input can lie three edits from one word but two from a different one.
        reader = c.Decoder(PUBLIC)
        wrong = next((s,i) for s,(i,d) in reader.table.items()
                     if d == 2 and i != 0 and c.distance(s,PUBLIC[0]) == 3)
        s, i = wrong
        self.assertNotEqual(reader.decode(s)["word"], PUBLIC[0])
        self.assertEqual(reader.decode(s)["word"], PUBLIC[i])

    def test_field_all_orientations(self):
        rng = random.Random(712)
        shuffled = []
        for w in PUBLIC:
            shuffled.append("".join("0132"[int(x)] if i in (0,2,3) else x for i,x in enumerate(w)))
        random_sample = rng.sample([c.packed(i) for i in range(1<<14)], 8)
        for words in (PUBLIC, OTHER, shuffled, random_sample, ["1230123"]):
            want = c.Counter(ref_rank(words, mask) for mask in range(128))
            profile = c.field_profile(c.numeric(words, c.DIGITS))
            self.assertEqual(profile["rank_counts"], {k:v//2 for k,v in want.items()})
            self.assertEqual(profile["rank"], min(want))
            self.assertEqual(profile["rank"], ref_rank(words, sum(1<<i for i in profile["conjugate_positions"])))
        self.assertEqual(c.audit(PUBLIC)["structure"]["field"]["rank_counts"], {4:1,5:13,6:50})

    def test_bases_and_overlap(self):
        for words, dim in ((PUBLIC,6), (OTHER,10)):
            info = c.structure(words,"0123")
            self.assertEqual(info["binary"]["rank"],dim)
            self.assertEqual(info["overlap"]["count"],20)
            levels = {int(info["binary"]["origin"],4)}
            for w in info["binary"]["basis"]:
                levels |= {a ^ int(w,4) for a in levels}
            self.assertEqual(len(levels), 1<<dim)
            self.assertTrue(set(c.numeric(words,"0123")) <= levels)
            f = info["field"]
            positions = set(f["conjugate_positions"])
            points = {tuple(map(int,f["origin"]))}
            for row in f["basis"]:
                points = {tuple(v^ref_times(t,int(k)) for v,k in zip(vec,row))
                          for t in range(4) for vec in points}
            self.assertEqual(len(points),4**f["rank"])
            for w in words:
                self.assertIn(tuple(ref_times(int(x),int(x)) if i in positions else int(x)
                                    for i,x in enumerate(w)), points)

    def test_mod4_by_explicit_expansion(self):
        rng = random.Random(34211)
        for length in range(1,6):
            rows = rng.sample(range(16384), length)
            direct = {(0,)*7}
            for row in rows:
                direct = {tuple((v+int(u)*a)%4 for v,u in zip(w,c.packed(row)))
                          for w in direct for a in range(4)}
            self.assertEqual(c.cyclic_order(rows), len(direct))
        prof = c.mod4_profile(c.numeric(PUBLIC,"0123"))
        self.assertEqual(prof["order"],512)
        self.assertEqual(prof["order_counts"],{512:3,1024:8,2048:148,4096:720,8192:1308})
        self.assertEqual(c.mod4_profile(c.numeric(OTHER,"0123"))["order"],4096)
        def evaluate(x, y):
            return sum(((x >> j)&3)*((y >> j)&3) for j in range(0,8,2)) % 4
        group = ["".join(str(evaluate(x,y)) for y in (1,4,16,64,21,45,145)) for x in range(256)]
        report = c.screen({"core":[],"pool":group})
        self.assertEqual(report["rule"], "pool_in_mod4_256")
        self.assertEqual(report["order"],256)
        maps = report["digit_maps"]
        self.assertTrue(all(sorted(t)==list("0123") for t in maps))
        self.assertEqual(c.cyclic_order(int("".join(t[int(x)] for t,x in zip(maps,w)),4)
                                        for w in group),256)

    def test_order512_scope(self):
        # Independently scramble each position in the 512-word family
        # containing the published example, then recover a correct map.
        def form(v,c):
            return (sum(((c>>(2*j))&3)*((v>>(2*j))&3) for j in range(4))
                    +2*(v>>8)*(c>>8))%4
        maps=("0321","0213","3201","0312","3120","2310","2301")
        cols=(1,4,16,64,277,69,81)
        pool=["".join(m[form(v,q)] for m,q in zip(maps,cols)) for v in range(512)]
        answer=c.screen({"core":[],"pool":pool})
        self.assertEqual(answer["rule"],"pool_in_mod4_512")
        self.assertEqual(answer["scope"],"supplied_pool")
        self.assertEqual(answer["order"],512)
        self.assertTrue(all(sorted(t)==list("0123") for t in answer["digit_maps"]))
        actual={tuple(int(t[int(x)]) for t,x in zip(answer["digit_maps"],w)) for w in pool}
        self.assertEqual(len(actual),512)
        for w in actual:
            for v in actual:
                self.assertIn(tuple((a+b)%4 for a,b in zip(w,v)),actual)
        extra=next(c.packed(i) for i in range(16384) if c.packed(i) not in pool)
        self.assertEqual(c.screen({"core":[],"pool":pool+[extra]})["status"],"undecided")

    def test_branch_inputs(self):
        for branch in (None, [], {}, {"core": PUBLIC, "pool": PUBLIC}, {"core": PUBLIC, "pool": None},
                       {"core": ["222222"]}, {"core": [PUBLIC[0]]*2}, {"core": [], "universe": []}):
            with self.assertRaises(ValueError):
                c.screen(branch)

    def test_branch_core(self):
        self.assertEqual(c.screen({"core":["1111111","1111112"]})["rule"],"conflict")
        self.assertEqual(c.screen({"core":FIVE})["rule"], "17_in_binary_5")
        self.assertEqual(c.screen({"core":OTHER})["rule"], "overlap_at_least_18")
        self.assertEqual(c.screen({"core":PUBLIC[:19]})["scope"],"all_words")
        self.assertEqual(c.screen({"core":PUBLIC[:2]})["status"],"undecided")

    def test_branch_pool(self):
        self.assertEqual(c.screen({"core":[],"pool":[]})["rule"], "insufficient_pool")
        self.assertEqual(c.screen({"core":[],"pool":[c.packed(i) for i in range(128)]})["rule"],
                         "pool_in_binary_7")
        data = [c.packed(i) for i in range(256)]
        self.assertEqual(c.screen({"core": [],"pool":data})["rule"],"pool_in_field_4")
        self.assertEqual(c.screen({"core": [],"pool":data+["0010000"]})["rule"],"pool_in_mod4_512")
        self.assertEqual(c.screen({"core": [],"pool":data+["0010000","0020000"]})["status"],"undecided")
        self.assertEqual(c.screen({"core": ["0000000"],"pool":["0000001"]})["usable"],0)

    def test_retained_set_and_pool(self):
        self.assertEqual(c.RETAINED, 7)
        for k, words in enumerate((PUBLIC, OTHER)):
            tr = str.maketrans("0123","ZXWY")
            reversed_words = [s[::-1].translate(tr) for s in words]
            self.assertEqual(c.screen({"core":reversed_words[:6]}, "WXYZ")["status"],"undecided")
            hit = c.screen({"core":reversed_words[:7]}, "WXYZ")
            self.assertEqual(hit["rule"], "retained_reference")
            self.assertEqual(hit["required_in_solution"], 7)
            self.assertEqual(hit["reference"], k)
            table = str.maketrans("0123",hit["map_0123_to"])
            variant = {x[::-1 if hit["reverse"] else 1].translate(table) for x in c.REFERENCES[k]}
            self.assertTrue(set(reversed_words[:7]) <= variant)
            pool = words + [c.packed(n) for n in range(12)]
            hit = c.screen({"core":[],"pool":pool})
            self.assertEqual(hit["rule"], "retained_reference")
            self.assertEqual(hit["scope"], "supplied_pool")
            self.assertGreaterEqual(hit["required_in_solution"], 9)

    def test_insertion_children(self):
        words="0001333 0010011 0111222 0132310 1101100 1120033 1222112 1300221 2020202 2232233 2303132 3033003 3210123 3312200 3331111".split()
        tr = str.maketrans("0123","QTPW")
        core=[s[::-1].translate(tr) for s in words]
        found=c.screen({"core":core},"PTQW")
        self.assertEqual(found["rule"], "insertion_children")
        self.assertEqual(found["scope"], "all_words")
        self.assertEqual(found["required_in_solution"],15)
        parents = {w[::-1].translate(tr) for w in c.PARENTS}
        for ref in found["fixed_children"]:
            w,j=ref["word"],ref["delete_at"]
            self.assertEqual(w[:j]+w[j+1:],ref["parent"])
            self.assertIn(ref["parent"],parents)
        self.assertIsNone(c.insertion_rule(core[:14],"PTQW"))
        kids = {w[:j]+x+w[j:] for w in c.PARENTS for x in "0123" for j in range(7)}
        self.assertEqual(len(kids),660)
        outside=list(itertools.islice((c.packed(i) for i in range(16384) if c.packed(i) not in kids),7))
        effect=c.screen({"core":[],"pool":sorted(kids)+outside[:6]})
        self.assertEqual(effect["rule"],"insertion_children")
        self.assertEqual(effect["scope"],"supplied_pool")
        self.assertEqual(effect["required_in_solution"],15)
        self.assertIsNone(c.insertion_rule([],"0123",sorted(kids)+outside))

    def test_extensions(self):
        self.assertEqual(c.additions(PUBLIC[:19]), PUBLIC[19:])
        with self.assertRaises(ValueError):
            c.additions(["0000000","0000001"])

    def test_cli(self):
        def run(*args):
            return subprocess.run([sys.executable, "-IB", HERE/"codebook.py",*args],
                                  text=True, capture_output=True)
        self.assertEqual(run("decode", HERE/"published.json", "0003332").returncode,0)
        miss = run("decode", HERE/"published.json", "10332")
        self.assertEqual(miss.returncode,1)
        self.assertEqual(json.loads(miss.stdout)[0]["status"],"outside")
        self.assertEqual(run("audit", HERE/"branch.json").returncode,2)
        self.assertEqual(run("decode", HERE/"published.json","invalid").returncode,2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
