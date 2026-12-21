"""Geometric reduction for a 20-term initial segment, with no height assumption.
Only integer arithmetic is required. Use Python 3.9+ with assertions enabled.
"""

from itertools import combinations
from functools import lru_cache

CORE = tuple(range(1, 21))


def diss(T):
    p = 1
    for n in T:
        q = p << n
        if p & q:
            return False
        p |= q
    return True


def delta(T):
    """Positive subset-sum differences."""
    s = {0}
    for x in T:
        s |= {i + x for i in s}
    return {a - b for a in s for b in s if a > b}


class Miss:
    """Bit i in miss(k) says the i-th dissociated tuple does not cover k."""

    def __init__(self, n):
        tables = [delta(T) for T in combinations(CORE, n) if diss(T)]
        self.rows = len(tables)
        self.maximum = max(map(max, tables))
        self.all = (1 << len(tables)) - 1
        self.common = set.intersection(*tables)
        self.bits = [0] + [
            sum(1 << i for i, m in enumerate(tables) if v not in m)
            for v in range(1, self.maximum + 1)
        ]

    def __call__(self, k):
        k = abs(k)
        return self.bits[k] if k <= self.maximum else self.all


def offset_bound(V, H):
    """An oriented non-half-integral coset, or an isolated high block.
    Its coordinates relative to the minimum are zero and elements of V.
    After excluding relations of net coefficient ±1, only differences
    and sums of three distinct representatives require testing.
    """
    b = H.maximum
    w = max(V)
    # Bit i represents the possibility 3t=i-b-3w. If no triple ever
    # needs a three-term sum, we leave all bits on.
    full = (1 << (2 * b + 3 * w + 1)) - 1

    @lru_cache(None)
    def maximal_sums(row_mask):
        return sum(1 << (b + i) for i in range(-b, b + 1) if not row_mask & H(i))

    @lru_cache(None)
    def compatible(a, c, d):
        not_covered = H(c - a) & H(d - a) & H(d - c)
        if not not_covered:
            return full
        return maximal_sums(not_covered) << (3 * w - a - c - d)

    nodes = 0

    def visit(T, U, possible):
        nonlocal nodes
        nodes += 1
        assert len(T) < 21
        while len(U) + len(T) >= 21:
            d = min(U)
            U.remove(d)
            m = possible
            for a, c in combinations(T, 2):
                m &= compatible(a, c, d)
                if not m:
                    break
            if m:
                visit(T + (d,), {j for j in U if j - d in V}, m)

    visit((0,), set(V), full)
    print("offset nodes", nodes, flush=True)


def color_bound(G, P):
    """A greedy partition into independent sets. G only stores forward edges."""
    P = P.copy()
    c = 0
    while P:
        S = P.copy()
        c += 1
        while S:
            v = min(S)
            S.remove(v)
            P.remove(v)
            S -= G[v]
    return c


def clique(G, P, k):
    if k == 0:
        return True
    if len(P) < k or color_bound(G, P) < k:
        return False
    while len(P) >= k:
        v = min(P)
        P.remove(v)
        if clique(G, P & G[v], k - 1):
            return True
    return False


def ceilings(D, H, half):
    # Integer case: vertices are the extra integers above 20.
    # Half case: vertices are twice the strictly half-integral outsiders.
    if half:
        U = range(1, 4 * D.maximum, 2)
        need = 21

        def pair(i, j):
            return not (D((j - i) // 2) & D((j + i) // 2))

        def triple(i, j, k):
            return not (
                H((j - i) // 2)
                & H((j + i) // 2)
                & H((k - i) // 2)
                & H((k + i) // 2)
                & H((k - j) // 2)
                & H((k + j) // 2)
            )
    else:
        U = range(21, 2 * D.maximum + 1)
        need = 25

        def pair(i, j):
            return not (D(i) & D(j) & D(j - i) & D(i + j))

        def triple(i, j, k):
            return not (
                H(i)
                & H(j)
                & H(k)
                & H(j - i)
                & H(i + j)
                & H(k - i)
                & H(i + k)
                & H(k - j)
                & H(j + k)
                & H(i + j + k)
                & H(i + j - k)
                & H(i - j + k)
                & H(-i + j + k)
            )

    G = {i: {j for j in U if j > i and pair(i, j)} for i in U}
    # For a proposed largest vertex c, require all pairs of smaller
    # vertices to be compatible with it, then bound the remaining clique.
    possible = []
    for c in U:
        P = {i for i in U if c in G[i]}
        J = {i: {j for j in P & G[i] if triple(i, j, c)} for i in P}
        if clique(J, P, need - 1):
            possible.append(c)
    print("half" if half else "integral", "largest surviving vertex", max(possible), flush=True)
    return max(possible)


def bounds():
    D, H = Miss(5), Miss(4)
    V = D.common
    print("bases", D.rows, H.rows, "maximum", D.maximum, H.maximum, "intersection", sorted(V))
    assert V == set(range(1, 28)) | {29}
    assert D.maximum == 86 and D.rows == 1328
    # The integer part lies in V if a noninteger occurs. A point above
    # 172 similarly forces everything <=86 into V. It adjoins to any
    # dissociated six among these. Prove their size bound directly.
    assert sum(sorted(V)[-6:]) <= 2 * D.maximum
    assert H.maximum + 2 * max(V) <= 2 * D.maximum
    candidates = V - set(CORE)
    assert all(
        any(diss(t) for t in combinations(sorted(set(CORE) | set(f), reverse=True), 6))
        for f in combinations(candidates, 5)
    )
    offset_bound(V, H)
    assert ceilings(D, H, True) == 65 and 2 * max(V) <= 65
    assert ceilings(D, H, False) == 78


if __name__ == "__main__":
    assert __debug__
    bounds()
