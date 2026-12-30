"""Exhaustive finite checks of Forest-exact.md.

Run with python3 -B audit_forest.py. Uses no external packages or data.
The calculation over minimal saturated graphs suffices for all saturated
supergraphs, since an absent contact stays absent under edge deletion.
"""
from itertools import combinations

from audit_upper import bit_indices, split_trees
from definitive import ceiling_size


def pop(mask):
    return bin(mask).count("1")


def b(r):
    return sum(i.bit_length() - 1 for i in range(1, r + 1))


def shape(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)

    def rooted(u, parent):
        return tuple(sorted(rooted(v, u) for v in adj[u] if v != parent))

    return min(rooted(root, -1) for root in range(n))


def hosts(steps):
    shapes = {(): ()}
    for n in range(2, steps + 1):
        shaped = {}
        for edges in shapes.values():
            for x in range(n - 1):
                extended = edges + ((x, n - 1),)
                shaped[shape(n, extended)] = extended
        shapes = shaped
        yield n, list(shaped.values())


def display_masks(n):
    trees = split_trees(n)
    hits = {}
    for a, b, c, d in combinations(range(n), 4):
        for x, y, z in ((b, c, d), (c, b, d), (d, b, c)):
            p, q = (1 << a) | (1 << x), (1 << y) | (1 << z)
            fail = 0
            for i, t in enumerate(trees):
                if not any((s & p == p and not s & q) or (s & q == q and not s & p)
                           for s in t):
                    fail |= 1 << i
            hits[frozenset((p, q))] = fail
    return hits


class Host:
    def __init__(self, edges):
        self.edges = edges
        r = self.r = len(edges)
        self.universe = (1 << r) - 1
        self.ground = list(combinations(range(r), 2))
        self.ids = {pair: 1 << k for k, pair in enumerate(self.ground)}
        self.mandatory = 0
        adj = [0] * r
        for x, y in self.ground:
            if set(edges[x]).intersection(edges[y]):
                adj[x] |= 1 << y
                adj[y] |= 1 << x
                self.mandatory |= self.ids[x, y]

        def reached(mask, i):
            group, prev = 1 << i, 0
            while prev != group:
                prev = group
                for u in bit_indices(group):
                    group |= adj[u] & mask
            return group

        self.connected = [True]
        self.internal = [0]
        self.inactive = [[0] * r]
        self.best = [0]
        for mask in range(1, self.universe + 1):
            comp = reached(mask, next(bit_indices(mask)))
            self.connected.append(comp == mask)
            self.internal.append(sum(self.ids[x, y] for x, y in combinations(bit_indices(mask), 2)))
            self.inactive.append([sum(self.pair(x, y) for x in bit_indices(mask))
                                  for y in bit_indices(self.universe ^ mask)])
            if mask != comp:
                self.best.append(None)
                continue
            good = []
            for v in bit_indices(mask):
                rest = mask ^ (1 << v)
                s = reached(rest, next(bit_indices(rest))) if rest else 0
                t = rest ^ s
                good.append(pop(mask) - 1 + self.best[s] + self.best[t])
            self.best.append(min(good))

        # Determine intervening chain edges by disconnecting the host.
        lst = []
        for x, y in self.ground:
            if self.pair(x, y) & self.mandatory:
                continue
            ks = [k for k in range(r) if k != x and k != y
                  and not (reached(self.universe ^ (1 << k), x) >> y & 1)]
            terms = [self.pair(x, k) | self.pair(k, y) for k in ks]
            lst.append((len(ks), self.pair(x, y), terms, x, y))
        self.nonunits = sorted(lst)

        self.root_cases = []
        for x in range(self.universe):
            if not self.connected[x] or not self.connected[self.universe ^ x]:
                continue
            possible = [(self.internal[p], r - 1 + b(r - pop(p) - 1))
                        for p in range(self.universe) if x & p == x and self.connected[p]]
            self.root_cases.append((x, self.inactive[x], possible))

    def pair(self, x, y):
        return self.ids[min(x, y), max(x, y)]

    def test_saturation(self):
        # Each strict path demand is an OR of terms, each term a pair of edges.
        masks = {self.mandatory}
        for _, _, terms, _, _ in self.nonunits:
            expanded = set()
            for h in masks:
                if any(h & m == m for m in terms):
                    expanded.add(h)
                else:
                    expanded.update(h | term for term in terms)
            keep = []
            for h in sorted(expanded, key=pop):
                if not any(s & h == s for s in keep):
                    keep.append(h)
            masks = keep
        minimum = min(map(pop, masks))
        assert minimum >= b(self.r)
        assert (minimum == b(self.r)) == (self.best[-1] == b(self.r))
        cases = 0
        for h in masks:
            for x, miss, candidates in self.root_cases:
                if any(not h & s for s in miss):
                    assert any(pop(h & ~retained) >= threshold
                               for retained, threshold in candidates), (self.edges, h, x)
                    cases += 1
        return len(masks), cases, minimum

    def test_all(self, display):
        bits = []
        fails = []
        for _, pair, _, i, j in self.nonunits:
            p = sum(1 << v for v in self.edges[i])
            q = sum(1 << v for v in self.edges[j])
            bits.append(pair)
            fails.append(display[frozenset((p, q))])
        all_tested = 1 << len(bits)
        irredundant = 0
        best = 0
        # Union of tree masks failing at least one listed quartet.
        fail_union = [0]
        for val in fails:
            fail_union += [u | val for u in fail_union]
        for qset in range(all_tested):
            direct = all(fail_union[qset] != fail_union[qset ^ (1 << k)]
                         for k in bit_indices(qset))
            good = self.mandatory
            decomposed = True
            for j, (_, pair, terms, _, _) in enumerate(self.nonunits):
                possible = any(good & term == term for term in terms)
                if qset >> j & 1:
                    if not possible:
                        decomposed = False
                        break
                elif possible:
                    good |= pair
            assert direct == decomposed, (self.edges, qset)
            if direct:
                irredundant += 1
                best = max(best, pop(qset))
        assert best <= ceiling_size(self.r + 1)
        assert (best == ceiling_size(self.r + 1)) == (self.best[-1] == b(self.r))
        return all_tested, irredundant


if __name__ == "__main__":
    print("n,shapes,minimum_saturated_shapes,minimal_graphs,rooted_cases,all_families,irredundant")
    for n, trees in hosts(9):
        display = display_masks(n) if n <= 8 else None
        tests = irr = graph = root = optimal = 0
        for edges in trees:
            p = Host(edges)
            g, r, minimum = p.test_saturation()
            graph += g
            root += r
            optimal += int(minimum == b(n - 1))
            if display is not None:
                a, i = p.test_all(display)
                tests += a
                irr += i
        print(n, len(trees), optimal, graph, root, tests if display is not None else "-",
              irr if display is not None else "-", sep=",", flush=True)
