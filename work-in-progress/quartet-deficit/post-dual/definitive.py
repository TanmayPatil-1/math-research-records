"""Construct the definitive caterpillar family and verify single-deletion displays.

Run python3 definitive.py. The dynamic program counts all binary display trees
of the full family, and all witnesses for each single deletion, through n=20. It also checks every constructed size through n=14.
No external dependencies.
"""

from collections import Counter
from functools import lru_cache
from math import comb

# A rooted binary tuple represents an unrooted tree after suppressing its root.
# A tuple whose entries are leaves in order represents a list, not a tree.
# Quartets are (a, b, c, d) with first pair against second pair.


def left_comb(leaves):
    tree = leaves[0]
    for x in leaves[1:]:
        tree = (tree, x)
    return tree


def right_comb(leaves):
    return left_comb(leaves[::-1])


def substitute(tree, leaf, replacement):
    if isinstance(tree, int):
        return replacement if tree == leaf else tree
    return tuple(substitute(t, leaf, replacement) for t in tree)


def ceiling_size(n):
    h = (n - 1).bit_length()
    return comb(n, 2) - n * h + 2**h - 1


def floor_size(n):
    return max(0, n - 3)


def division(n, size):
    """Use the most nearly balanced admissible ordered gluing."""
    for p in range(n // 2, 1, -1):
        q = n - p
        child_total = size - (p - 1) * (q - 1)
        lo = max(floor_size(p), child_total - ceiling_size(q))
        hi = min(ceiling_size(p), child_total - floor_size(q))
        if lo <= hi:
            return p, hi, child_total - hi
    return None


def family(order, size=None):
    """Map each quartet of the family to an explicit tree witnessing deletion."""
    n = len(order)
    if size is None:
        size = ceiling_size(n)
    if n < 2 or size < floor_size(n) or size > ceiling_size(n):
        raise ValueError("size out of range")
    if n <= 3:
        return {}
    split = division(n, size)
    if split is None:
        # Insert a new sibling of the old first leaf.
        x, a = order[0], order[1]
        result = {q: substitute(tree, a, (x, a))
                  for q, tree in family(order[1:], size - 1).items()}
        result[(x, a, order[2], order[-1])] = left_comb(
            (x, order[2], a) + order[3:]
        )
        return result
    p, left_size, right_size = split
    x, w, z, y = order[: p - 1], order[p - 1], order[p], order[p + 1 :]
    a = x + (z,)
    b = (w,) + y
    result = {}
    for quad, tree in family(a, left_size).items():
        result[quad] = substitute(tree, z, (w, (z, right_comb(y))))
    for quad, tree in family(b, right_size).items():
        result[quad] = substitute(tree, w, (z, (w, left_comb(x))))
    for i in range(1, len(a)):
        for j in range(1, len(b)):
            if i == len(x) and j == 1:
                result[(x[0], w, z, y[-1])] = left_comb(a + b)
            else:
                quad = a[i - 1 : i + 1] + b[j - 1 : j + 1]
                result[quad] = (
                    (left_comb(a[:i]), left_comb(b[:j])),
                    (right_comb(a[i:]), right_comb(b[j:])),
                )
    return result


def cuts(tree):
    """Return leaf masks for every subtree, including leaves and the root."""
    if isinstance(tree, int):
        return [1 << tree]
    left, right = map(cuts, tree)
    assert left[-1] & right[-1] == 0
    return left + right + [left[-1] | right[-1]]


def check_tree(n, tree, encoded, deleted=None):
    """Test quartet display directly by finding an edge separating both pairs."""
    sides = cuts(tree)
    assert sides[-1] == (1 << n) - 1
    for q, (a, b) in encoded.items():
        displayed = any(
            (s & a == a and s & b == 0) or (s & b == b and s & a == 0)
            for s in sides
        )
        assert displayed == (q != deleted), (n, q, deleted, tree)


def explicit(n, size=None):
    order = tuple(range(n))
    if size is None:
        size = ceiling_size(n)
    witnesses = family(order, size)
    assert len(witnesses) == size
    encoded = {}
    for q in witnesses:
        a, b, c, d = q
        assert len(set(q)) == 4
        encoded[q] = ((1 << a) | (1 << b), (1 << c) | (1 << d))
    check_tree(n, left_comb(order), encoded)
    for q, tree in witnesses.items():
        check_tree(n, tree, encoded, q)
    return tuple(witnesses)


def count_all(n, quartets, baseline=1):
    """Count displays by all unordered binary decompositions with leaf n-1 rooted.

    For a clade S store counts indexed by the set of failed quartets.
    Union combines failures at its edge and in the two child subtrees.
    Two or more failures cannot contribute to any desired entry.
    """
    top = (1 << (n - 1)) - 1
    first = [0] * (top + 1)
    second = [0] * (top + 1)
    for k, (a, b, c, d) in enumerate(quartets):
        for leaf in (a, b, c, d):
            if leaf == n - 1:
                continue
            bucket = first if leaf in (a, b) else second
            bucket[1 << leaf] |= 1 << k
    for s in range(1, top + 1):
        lo = s & -s
        if s != lo:
            first[s] = first[lo] ^ first[s ^ lo]
            second[s] = second[lo] ^ second[s ^ lo]

    @lru_cache(None)
    def count(s):
        if not s & (s - 1):
            return ((0, 1),)
        own = first[s] & second[s]
        if own & (own - 1):
            return ()
        ways = Counter()
        rest = s ^ (s & -s)
        right = rest
        # The first leaf is always in the left subtree, avoiding double counts.
        while right:
            left = s ^ right
            for m, a in count(left):
                before = m | own
                if not before & (before - 1):
                    for z, b in count(right):
                        failure = before | z
                        if not failure & (failure - 1):
                            ways[failure] += a * b
            right = (right - 1) & rest
        return tuple(ways.items())

    counts = dict(count(top))
    assert counts.get(0, 0) == baseline
    one = [counts[1 << k] for k in range(len(quartets))]
    assert min(one) >= 1
    return min(one), max(one), sum(one)


if __name__ == "__main__":
    print("n,quartets,full_displays,min_single_witnesses,max_single_witnesses,total_single_witnesses")
    for n in range(4, 21):
        quartets = explicit(n)
        print(n, len(quartets), 1, *count_all(n, quartets), sep=",", flush=True)

    for n in range(4, 15):
        for size in range(floor_size(n), ceiling_size(n)):
            count_all(n, explicit(n, size))
