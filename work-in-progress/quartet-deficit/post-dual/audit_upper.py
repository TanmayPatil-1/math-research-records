"""Check the dimensions and component losses of Quartet-upper.md.

Run with python3 -B audit_upper.py. No external packages or inputs.
"""
from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random

from audit_quartets import rank
from definitive import family


def bit_indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask -= low


def split_trees(n):
    """All unrooted binary trees, represented by their sets of internal splits."""
    top = (1 << (n - 1)) - 1

    @lru_cache(None)
    def build(s):
        if not s & (s - 1):
            return (frozenset(),)
        trees = []
        rest = s ^ (s & -s)
        a = rest
        while a:
            for u, v in product(build(a), build(s ^ a)):
                trees.append(u | v | {s})
            a = (a - 1) & rest
        return trees

    return [t - {top} for t in build(top)]


class Cases:
    def __init__(self, n):
        self.n = n
        self.top = (1 << (n - 1)) - 1
        self.trees = split_trees(n)
        self.all = (1 << len(self.trees)) - 1
        self.shape_ok = set()
        self.hits = []
        self.rows = []
        self.hits_by_id = {}
        self.v = {}
        self.pairs = list(combinations(range(n - 1), 2))
        self.mask = dict()
        for s in range(1, self.top + 1):
            self.v[s] = sum(1 << i for i, (a, b) in enumerate(self.pairs)
                            if s >> a & 1 and s >> b & 1)
        for i, t in enumerate(self.trees):
            for s in t:
                self.mask[s] = self.mask.get(s, 0) | (1 << i)
        for a, b, c, d in combinations(range(n), 4):
            for x, y, z in [(b, c, d), (c, b, d), (d, b, c)]:
                p, q = (1 << a) | (1 << x), (1 << y) | (1 << z)
                hit = 0
                for s in self.mask:
                    if s & p == p and not s & q or s & q == q and not s & p:
                        hit |= self.mask[s]
                self.hits_by_id[frozenset((p, q))] = len(self.hits)
                self.hits.append(hit)
                self.rows.append(sum(1 << i for i, (a0, b0) in enumerate(self.pairs)
                                     if (p >> a0 & q >> b0 & 1)
                                     or (p >> b0 & q >> a0 & 1)))
        self.checked = self.at_max = self.cut_max = 0

    def verify(self, q):
        genuine = self.all
        private = []
        for i in q:
            hit = self.hits[i]
            private = [p & hit for p in private] + [genuine & ~hit]
            if not all(private):
                return
            genuine &= hit
        if not genuine:
            return

        bs = frozenset(s for s, masks in self.mask.items() if not genuine & ~masks)
        used = set(s for s, masks in self.mask.items() if genuine & masks)
        groups = []
        for mask in private:
            if bs:
                missing, idx = min(((bs - self.trees[t], t) for t in bit_indices(mask)),
                                   key=lambda p: (len(p[0]), p[1]))
            else:
                missing, idx = bs, next(bit_indices(mask))
            used.update(self.trees[idx])
            if not missing:
                continue
            current, keep = set(missing), []
            for group in groups:
                if group.isdisjoint(missing):
                    keep.append(group)
                else:
                    current.update(group)
            groups = keep + [current]

        assert set().union(*groups) == bs
        c = len(groups)
        lost_pairs = sum(len(a) * len(b) for a, b in combinations(groups, 2))
        rows = [self.rows[i] for i in q]
        assert rank(rows) == len(q)
        dimw = rank(self.v[s] for s in used | {self.top})
        assert dimw - len(q) >= 2 * self.n - 5 - c
        assert dimw <= comb(self.n - 1, 2) - lost_pairs
        assert len(q) <= comb(self.n - 3, 2) + c - lost_pairs
        self.checked += 1
        self.at_max += int(len(q) == comb(self.n - 3, 2) + 1)
        self.cut_max = max(self.cut_max, len(q))

    def test(self):
        n = self.n
        # For n <= 6 the number of cherries distinguishes the unlabelled shapes.
        if n <= 6:
            for t, tree in enumerate(self.trees):
                cherries = sum(bin(s).count("1") in (2, n - 2) for s in tree)
                if cherries in self.shape_ok:
                    continue
                self.shape_ok.add(cherries)
                shown = [i for i, h in enumerate(self.hits) if h >> t & 1]
                assert len(shown) == comb(n, 4)
                for mask in range(1 << len(shown)):
                    self.verify([shown[i] for i in bit_indices(mask)])
        else:
            rng = Random(762134 * n)
            for _ in range(400):
                t = rng.randrange(len(self.trees))
                shown = [i for i, h in enumerate(self.hits) if h >> t & 1]
                rng.shuffle(shown)
                q, trees, priv = [], self.all, []
                for i in shown:
                    h = self.hits[i]
                    if trees & ~h and all(p & h for p in priv):
                        q.append(i)
                        priv = [p & h for p in priv] + [trees & ~h]
                        trees &= h
                self.verify(q)
                self.verify(q[:rng.randrange(len(q))])
        # Independently insert the definitive lower construction.
        self.verify([self.hits_by_id[frozenset(((1 << a) | (1 << b), (1 << c) | (1 << d)))]
                     for a, b, c, d in family(tuple(range(n)))])
        print(n, len(self.trees), self.checked, self.cut_max, self.at_max, sep=",", flush=True)


if __name__ == "__main__":
    print("n,binary_trees,irredundant_samples,largest_size,tight_samples")
    for n in range(4, 9):
        Cases(n).test()
