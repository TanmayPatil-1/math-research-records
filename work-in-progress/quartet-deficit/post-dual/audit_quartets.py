"""Independent checks of the counts, cut witnesses and rank lemmas.

Run with python3 -B audit_quartets.py. All inputs are generated locally.
"""
from array import array
from itertools import combinations
from math import comb
from random import Random

import definitive as md
import incompatible as mi


def counts(limit):
    # The arrays come directly from the recursive split products. No logs.
    gains = array("q", (0, 0))
    defs = array("q", (0, 0))
    lastk = 1
    for n in range(2, limit + 1):
        p = n // 2
        q = n - p
        defs.append(defs[p] + defs[q] + (p - 1) * (q - 1))
        gains.append(gains[p] + gains[q] + max(p - 2, 0) * max(q - 2, 0))
        assert md.ceiling_size(n) == defs[-1]
        assert mi.gain(n) == gains[-1]
        if n < 4:
            continue
        if n >= 15:
            assert gains[n - 1] + 1 >= (p - 2) * (q - 2)
        if n <= 2048:
            vals = [(1 + k * (n - k - 2) + gains[n - k - 1], -k)
                    for k in range(1, n - 2)]
            value, negk = max(vals)
            k = -negk
        else:
            # The upper envelope of the concave objective can only move right.
            k = lastk
            value = 1 + k * (n - k - 2) + gains[n - k - 1]
            while True:
                more = 1 + (k + 1) * (n - k - 3) + gains[n - k - 2]
                if more <= value:
                    break
                k += 1
                value = more
        lastk = k
        assert (k, n - k - 1, value) == mi.parameters(n)
        assert value <= comb(n - 3, 2) + 2
        assert defs[-1] <= comb(n - 3, 2) + 1
        if n >= 11:
            assert value >= 1 + (n - 2)**2 // 4 + (q - 4)**2 // 4
        if n >= 16:
            assert 1 + k * (n - k - 2) <= prev + 1
        prev = value
        if n in (25, 100, 1000, 10000, 100000, 1000000):
            print("formula", n, "K", k, "incompatible", value, "definitive", defs[-1], flush=True)


def bitcheck(n, family, definitive):
    left, right = [0] * n, [0] * n
    support = set()
    for j, (a, b, c, d) in enumerate(family):
        assert len(set((a, b, c, d))) == 4
        support.update((a, b, c, d))
        left[a] |= 1 << j
        left[b] |= 1 << j
        right[c] |= 1 << j
        right[d] |= 1 << j
        if definitive:
            assert max(a, b) < min(c, d)
    assert len(support) == n
    tips = [(1 << x, left[x], right[x], 0) for x in range(n)]

    def rows(tree):
        if isinstance(tree, int):
            return tips[tree]
        a, b = tree
        x, p, q, fail1 = rows(a)
        y, r, s, fail2 = rows(b)
        assert not x & y
        i, j = p ^ r, q ^ s
        return x | y, i, j, fail1 | fail2 | (i & j)

    for i, tree in enumerate(family.values()):
        leaves, x, y, failed = rows(tree)
        assert leaves == (1 << n) - 1 and not (x | y)
        assert failed == 1 << i, (n, i, failed)


def contradiction(m, k, quartets):
    # Start solely from the quartet list. For a crossing carrier step,
    # identify equal colors using the quartets that mention precisely its
    # two carrier vertices. Saturate the resulting equivalence relation
    # whenever two oriented intervals forced to span the same color classes
    # have a complete grid between them. Hence their endpoints cannot differ.
    assert (m, 0, m + k, m - 1) in quartets
    rows = [0] * (m - 1)
    for a, b, c, d in quartets:
        if a < m:
            assert a + 1 == b < c and c + 1 == d
            rows[a] |= 1 << c
    for h in range(k):
        parent = list(range(m))

        def root(i):
            while i != parent[i]:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i

        for a, b, c, d in quartets:
            if (a, b) == (m + h, m + h + 1):
                parent[root(c)] = root(d)
        # For each carrier step collect possible connecting intervals from
        # the maximal runs of leaf-order adjacency in the actual grid rows.
        possible = set()
        for i in range(m - 1):
            mask = rows[i]
            for j in range(i + 1, m):
                mask &= rows[j - 1]
                if not mask:
                    break
                rest = mask
                while rest:
                    p = (rest & -rest).bit_length() - 1
                    stop = (rest | (rest - 1)) + 1
                    q = (stop & -stop).bit_length() - 1
                    rest &= ~((1 << q) - 1)
                    if q > p:
                        possible.add((i, j, p, q))
        while root(0) != root(m - 1):
            for i, j, p, q in possible:
                a, b = root(i), root(j)
                if a != b and a == root(p) and b == root(q):
                    parent[a] = b
                    break
            else:
                raise AssertionError(("no certificate", m, k, h))


def large_trees():
    for n in (21, 25, 31, 32, 33, 47, 64, 73, 96, 127, 128):
        k, m, total = mi.parameters(n)
        fam = mi.family(m, mi.balanced(m, k))
        assert len(fam) == total
        bitcheck(n, fam, False)
        contradiction(m, k, fam)
        del fam
        fam = md.family(tuple(range(n)))
        assert len(fam) == md.ceiling_size(n)
        bitcheck(n, fam, True)
        print("tree witnesses", n, "incompatible", total, "definitive", len(fam), flush=True)
        del fam


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            p = x.bit_length()
            if p in basis:
                x ^= basis[p]
            else:
                basis[p] = x
                break
    return len(basis)


def projection_tests(samples):
    rng = Random(6530287)
    for trial in range(samples):
        n = rng.randrange(4, 19)
        top = (1 << (n - 1)) - 1
        pairs = list(combinations(range(n - 1), 2))

        def tree():
            clades = []
            pool = [1 << i for i in range(n - 1)]
            while len(pool) > 1:
                x = pool.pop(rng.randrange(len(pool)))
                y = pool.pop(rng.randrange(len(pool)))
                clades.append(x | y)
                pool.append(x | y)
            return clades

        def v(a):
            return sum(1 << t for t, (i, j) in enumerate(pairs)
                       if a >> i & 1 and a >> j & 1)

        splitset = tree()[:-1]
        chosen = rng.sample(splitset, rng.randrange(len(splitset) + 1))
        other = tree()
        projected = []
        for subtree in other:
            out, offset = 0, 0
            for a in chosen:
                first = (a & -a).bit_length() - 1
                for i in range(n - 1):
                    if not (a >> i & 1) or i == first:
                        continue
                    for j in range(n - 1):
                        if a >> j & 1:
                            continue
                        if subtree >> j & 1:
                            out ^= ((subtree >> first ^ subtree >> i) & 1) << offset
                        offset += 1
            projected.append(out)
        conflicts = sum(any((s & a) and (s & ~a) and (a & ~s) for a in chosen)
                        for s in other)
        assert conflicts >= len(set(chosen) - set(other))
        assert rank(projected) == conflicts
        assert rank(map(v, other)) == n - 2
    print("rank samples", samples, flush=True)


if __name__ == "__main__":
    counts(10**6)
    projection_tests(10000)
    large_trees()

