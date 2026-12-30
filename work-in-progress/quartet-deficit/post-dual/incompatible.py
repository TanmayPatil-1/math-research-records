"""Recursive minimal incompatibility grids, with direct and exhaustive checks.

Each active node is represented as (start, middle, end) in the ordered bulk.
The half-open intervals [start,middle) and [middle,end) are its two children.
Levels are lists of nodes in order.
"""
from definitive import left_comb, right_comb, check_tree, count_all, substitute
from functools import lru_cache
from math import comb


def depth(n):
    return ((n - 1) // 3).bit_length()


def gain(n):
    a = (n - 1).bit_length()
    b = depth(n)
    return comb(n, 2) - n * (a + b) + 2**a + 3 * 2**b - 4


def parameters(n):
    """Choose K, N maximizing 1 + K(N-1) + F(N), N = n-K-1."""
    for k in range(1, n - 2):
        m = n - k - 1
        if k + 1 >= (m - 1).bit_length() + depth(m):
            return k, m, 1 + k * (m - 1) + gain(m)
    raise ValueError("at least four leaves needed")


def balanced(m, k):
    levels = [[] for _ in range(k)]

    def divide(left, right, step):
        if right - left < 4 or step == k:
            return
        mid = (left + right) // 2
        levels[step].append((left, mid, right))
        divide(left, mid, step + 1)
        divide(mid, right, step + 1)

    divide(0, m, 0)
    return levels


def merged(trees):
    return left_comb(tuple(trees))


def family(m, levels):
    """Map quartets to single-deletion trees. The bulk leaves are 0,...,m-1."""
    k = len(levels)
    assert k and m >= 2
    s = tuple(range(m))
    w = tuple(range(m, m + k + 1))
    result = {}

    def add(q, tree):
        assert len(set(q)) == 4 and tuple(sorted(q[:2])) != tuple(sorted(q[2:]))
        assert q not in result
        result[q] = tree

    add((w[0], s[0], w[-1], s[-1]), (left_comb(s), left_comb(w)))
    total = 1 + k * (m - 1)
    for h, nodes in enumerate(levels, start=1):
        left_w = left_comb(w[:h])
        right_w = right_comb(w[h:])

        def joined(left_s, right_s):
            return ((left_s, left_w), (right_s, right_w))

        def link(x, y, at):
            # at is the natural-order cut for this particular deletion.
            add((w[h - 1], w[h], x, y), joined(left_comb(s[:at]), right_comb(s[at:])))

        cursor = 0
        for left, mid, right in nodes:
            assert cursor <= left <= mid - 2 and mid <= right - 2 and right <= m
            for t in range(cursor + 1, left + 1):
                link(s[t - 1], s[t], t)
            link(s[left], s[mid], left + 1)
            link(s[mid - 1], s[right - 1], mid + 1)
            total += (mid - left - 2) * (right - mid - 2)
            for i in range(left + 1, mid):
                for j in range(mid + 1, right):
                    shore0 = [left_comb(s[left:i]), left_comb(s[mid:j])]
                    shore1 = [right_comb(s[i:mid]), right_comb(s[j:right])]
                    if left:
                        shore0.append(left_comb(s[:left]))
                    if right < m:
                        shore1.append(right_comb(s[right:]))
                    add((i - 1, i, j - 1, j), joined(merged(shore0), merged(shore1)))
            cursor = right - 1
        for t in range(cursor + 1, m):
            link(s[t - 1], s[t], t)
    assert len(result) == total
    return result


def validate(n, witnesses):
    encoded = {
        q: ((1 << a) | (1 << b), (1 << c) | (1 << d))
        for q in witnesses
        for a, b, c, d in (q,)
    }
    assert len({tuple(sorted(v)) for v in encoded.values()}) == len(encoded)
    for q, tree in witnesses.items():
        check_tree(n, tree, encoded, q)
    return tuple(witnesses)


def explicit(m, levels):
    return validate(m + len(levels) + 1, family(m, levels))


@lru_cache(None)
def gain_plan(n, k, extra):
    """Return a tuple of (depth,start,middle,end) quadruples, or None."""
    if extra == 0:
        return ()
    if not k or n < 6 or extra < 0 or extra > gain(n):
        return None
    if extra <= gain(n - 1):
        prior = gain_plan(n - 1, k, extra)
        if prior is not None:
            return prior
    for p in range(n // 2, 2, -1):
        q = n - p
        remain = extra - (p - 2) * (q - 2)
        for x in range(max(0, remain - gain(q)), min(gain(p), remain) + 1):
            left = gain_plan(p, k - 1, x)
            right = gain_plan(q, k - 1, remain - x)
            if left is not None and right is not None:
                return (((0, 0, p, n),) +
                        tuple((h + 1, i, j, e) for h, i, j, e in left) +
                        tuple((h + 1, i + p, j + p, e + p) for h, i, j, e in right))
    return None


def at_size(n, size):
    """Construct any requested size n-2 through L(n) with all n leaves used."""
    if not n - 2 <= size <= parameters(n)[-1]:
        raise ValueError("outside the guaranteed interval")
    for k in range(1, n - 2):
        m = n - k - 1
        extra = size - 1 - k * (m - 1)
        plan = gain_plan(m, k, extra)
        if plan is not None:
            levels = [[] for _ in range(k)]
            for h, i, j, e in plan:
                levels[h].append((i, j, e))
            return family(m, levels)
    prior = at_size(n - 1, size - 1)
    (a, b, c, d), tree = prior.popitem()
    x = n - 1
    result = {q: substitute(t, a, (x, a)) for q, t in prior.items()}
    result[(a, x, c, d)] = substitute(tree, b, (x, b))
    result[(x, b, c, d)] = substitute(tree, a, (x, a))
    return result


if __name__ == "__main__":
    print("n,bulk,steps,quartets,full_displays,min_deletion_displays,max_deletion_displays")
    for n in range(4, 21):
        k, m, length = parameters(n)
        quartets = explicit(m, balanced(m, k))
        assert len(quartets) == length
        low, high, _ = count_all(n, quartets, 0)
        print(n, m, k, length, 0, low, high, sep=",", flush=True)

    for n in range(4, 16):
        for size in range(n - 2, parameters(n)[-1] + 1):
            witnesses = at_size(n, size)
            assert len(witnesses) == size
            assert set().union(*map(set, witnesses)) == set(range(n))
            count_all(n, validate(n, witnesses), 0)
