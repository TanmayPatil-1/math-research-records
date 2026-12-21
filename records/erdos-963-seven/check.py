"""Exhaust the integer interval independently of the Lean certificate."""
from itertools import combinations

GROUND = tuple(range(1, 48))
EXAMPLE = frozenset(GROUND) - {40, 45}

# These six rows also appear in Sharp47.lean.
ROWS = [
    (20, 31, 37, 40, 42, 43, 44),
    (23, 26, 29, 35, 45, 46, 47),
    (22, 33, 40, 41, 42, 44, 47),
    (21, 32, 39, 40, 41, 43, 46),
    (20, 32, 38, 41, 43, 44, 45),
    (20, 31, 38, 39, 40, 42, 45),
]


def sevens(start=0, picked=(), mask=1):
    """Bit j is set exactly when j is a subset sum of picked."""
    if len(picked) == 7:
        yield frozenset(picked)
        return
    stop = len(GROUND) - (7 - len(picked)) + 1
    for i in range(start, stop):
        x = GROUND[i]
        shifted = mask << x
        if not (mask & shifted):
            yield from sevens(i + 1, picked + (x,), mask | shifted)


def direct(row):
    sums = {sum(t) for k in range(len(row) + 1) for t in combinations(row, k)}
    return len(sums) == 2 ** len(row)


def omissions(edges):
    return [(x, y) for x, y in combinations(GROUND, 2)
            if all(x in e or y in e for e in edges)]


def main():
    if not __debug__:
        raise SystemExit("Please run Python with assertions enabled.")
    assert len(EXAMPLE) == 45
    edges = set(sevens())
    assert len(edges) == 25
    assert all(direct(e) for e in edges)
    assert all(len(e) == 7 and frozenset(e) in edges for e in ROWS)
    assert set(ROWS[0]).isdisjoint(ROWS[1])
    assert omissions(ROWS) == omissions(edges) == [(40, 45)]
    assert not any(e <= EXAMPLE for e in edges)
    six = (1, 2, 4, 8, 16, 32)
    assert set(six) <= EXAMPLE and direct(six)
    assert len(EXAMPLE | {-x for x in EXAMPLE} | {0}) == 91
    print("25 dissociated sevens in [1,47].")
    print("The unique largest obstruction omits 40 and 45. Its dimension is 6.")


if __name__ == "__main__":
    main()
