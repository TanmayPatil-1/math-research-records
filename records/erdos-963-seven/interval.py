"""Remove every dissociated seven-set by deleting vertices outside a fixed seed."""

from collections import Counter


def bit(i):
    return 1 << (i - 1)


def asbits(A):
    return sum(map(bit, A))


def bits(u):
    while u:
        yield (u & -u).bit_length()
        u &= u - 1


def obstructions(n, base):
    fixed = asbits(base)
    raw = set()
    total = 0

    def visit(top, k, p, pattern):
        nonlocal total
        if k == 0:
            raw.add(pattern)
            total += 1
            return
        for i in range(top, k - 1, -1):
            s = p << i
            if not p & s:
                visit(i - 1, k - 1, p | s, pattern | (bit(i) & ~fixed))

    visit(n, 7, 1, 0)
    # Minimal constraints. Supersets impose no further restriction.
    mini = []
    for a in raw:
        t = (a - 1) & a
        while t and t not in raw:
            t = (t - 1) & a
        if t == 0:
            mini.append(a)
    print(
        "sevens, distinct conflicts, minimal conflicts", total, len(raw), len(mini), flush=True
    )
    assert 0 not in raw
    return mini


def classify(n, base, target):
    masks = obstructions(n, base)

    def count(t):
        return bin(t).count("1")

    freq = Counter(i for m in masks for i in bits(m))
    # Put shorter conflicts first. Rows meeting frequently occurring points
    # are useful when branching, too.
    masks.sort(key=lambda m: (count(m), -sum(freq[i] for i in bits(m)), m))
    delete = [0] * (n + 1)
    for j, m in enumerate(masks):
        for i in bits(m):
            delete[i] |= 1 << j
    solutions = set()
    calls = 0

    def hit(C, pinned, H, room):
        nonlocal calls
        calls += 1
        if not H:
            solutions.add(tuple(bits(C)))
            return
        if room == 0:
            return
        # A disjoint collection of conflicts forces one deletion per row.
        active = H
        budget = room
        best = None
        minlen = 8
        while active:
            if budget == 0:
                return
            budget -= 1
            idx = (active & -active).bit_length() - 1
            E = masks[idx] & ~pinned
            if E == 0:
                return
            m = count(E)
            if m < minlen:
                minlen = m
                best = E
            for i in bits(E):
                active &= ~delete[i]
        for i in sorted(bits(best), key=lambda i: -freq[i]):
            hit(C ^ bit(i), pinned, H & ~delete[i], room - 1)
            pinned |= bit(i)

    hit((1 << n) - 1, 0, (1 << len(masks)) - 1, n - target)
    print("deletion tree nodes", calls, "solutions", len(solutions), flush=True)
    return solutions


def examples():
    holes = [
        (47, (40, 45)),
        (51, (38, 41, 44, 47, 49, 50)),
        (51, (39, 43, 44, 46, 49, 50)),
        (51, (41, 42, 43, 44, 47, 50)),
        (51, (41, 42, 43, 47, 48, 50)),
        (53, (41, 43, 44, 45, 46, 49, 50, 52)),
    ]
    return {tuple(i for i in range(1, n + 1) if i not in omitted) for n, omitted in holes}


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    from prefix import bounds, CORE

    bounds()
    F = examples()
    assert len(F) == 6 and all(len(A) == 45 for A in F)
    doubled = tuple(2 * x for x in CORE)
    halves = {A for A in F if set(doubled) <= set(A)}
    assert len(halves) == 4
    assert classify(65, doubled, 45) == halves
    assert classify(78, CORE, 45) == F
    print("Verified all six integral and four half-integral possibilities.")


if __name__ == "__main__":
    main()
