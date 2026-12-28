"""Exercise family lookup and verify each returned coordinate map directly."""
from pathlib import Path
import itertools
import random
import sys
import unittest

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import region
import codebook

def as_words(a,symbols="0123"):
    return ["".join(symbols[v] for v in row) for row in sorted(a)]

def explicit(triple):
    def form(column,value):
        t=(column>>8)*(value>>8)*2
        for i in range(4):t+=((column>>(2*i))&3)*((value>>(2*i))&3)
        return t%4
    return {"".join(str(form(k,x)) for k in [1,4,16,64,*triple]) for x in range(512)}

class Tests(unittest.TestCase):
    def setUp(self):
        self.table=region.load()

    def check_return(self,words,alphabet,report,expected):
        self.assertEqual(report["family"],expected)
        order=report["read_positions"]
        maps=report["maps"]
        self.assertEqual(sorted(order),list(range(7)))
        self.assertEqual(len(maps),7)
        for m in maps:self.assertEqual(sorted(m),list("0123"))
        image={"".join(m[alphabet.index(w[j])] for j,m in zip(order,maps)) for w in words}
        target=explicit(report["columns"])
        self.assertTrue(image<=target)
        self.assertEqual(len(image),len(words))
        self.assertEqual(report["columns"],self.table[expected][:3])
        self.assertEqual(report["rule"],self.table[expected][-1])
        self.assertEqual(report["status"],"undecided" if report["rule"]=="open" else "prune")

    def test_every_row(self):
        for i,row in enumerate(self.table):
            words=sorted(explicit(row[:3]))
            self.assertEqual(len(words),512)
            info=region.inspect(words,tables=self.table)
            self.check_return(words,"0123",info,i)

    def test_signed_permutations(self):
        rng=random.Random(23214)
        alphabet="JQKT"
        for idx in (0,1,2,4,6,7,11,17,41,75,100,125,173,204,288,303):
            raw=sorted(explicit(self.table[idx][:3]))
            cols=rng.sample(range(7),7)
            shifts=[rng.randrange(4) for _ in range(7)]
            signs=rng.choices((-1,1),k=7)
            data=["".join(alphabet[(signs[j]*int(w[j])+shifts[j])%4] for j in cols) for w in raw]
            rng.shuffle(data)
            result=region.inspect(data,alphabet,self.table)
            self.check_return(data,alphabet,result,idx)

    def test_example(self):
        public=codebook.strict_json(HERE/"published.json")
        self.check_return(public,"0123",region.inspect(public),2)
        self.assertEqual(region.inspect(codebook.strict_json(HERE/"second.json"))["rule"],"over_512")

    def test_edge_cases(self):
        self.assertEqual(region.inspect(["0000000"])["rule"],"order_at_most_256")
        wordlist=["".join(x) for x in itertools.product("0123",repeat=4)]
        points=[w+h+"00" for w in wordlist for h in "02"]
        self.assertEqual(region.inspect(points)["rule"],"two_symbol_column")
        points=[w[0]+w[0]+w+w[3] for w in wordlist]
        self.assertEqual(region.inspect(points)["rule"],"order_at_most_256")
        points+=[w[:6]+str((int(w[6])+2)%4) for w in points]
        self.assertEqual(region.inspect(points)["rule"],"small_projection")
        points=["".join(x) for x in itertools.product("0123","0123","02","02","02","02","02")]
        self.assertEqual(region.inspect(points)["rule"],"too_few_parities")
        self.assertEqual(region.inspect([codebook.packed(x) for x in range(513)])["rule"],"over_512")
        for bad in ([],["0000000","0000000"],{"core":[]},["00000*0"]):
            with self.assertRaises(ValueError):
                region.inspect(bad)

if __name__=="__main__":unittest.main()
