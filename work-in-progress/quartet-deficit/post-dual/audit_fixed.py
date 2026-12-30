"""Check the load inequality and all minimizing saturated graphs on small hosts.

Usage: python3 -B audit_fixed.py
No external dependencies. Bit masks index host edges and graph pairs separately.
"""
from functools import lru_cache
from itertools import combinations, product

from audit_forest import Host, hosts, pop, bit_indices


def minimal_saturated(host):
    """Keep inclusion minimal solutions after each path requirement."""
    masks = [host.mandatory]
    for _, _, terms, _, _ in host.nonunits:
        expanded = set()
        for h in masks:
            if any(h & pair == pair for pair in terms):
                expanded.add(h)
            else:
                expanded.update(h | pair for pair in terms)
        masks = []
        for h in sorted(expanded, key=pop):
            if not any(h & m == m for m in masks):
                masks.append(h)
    return masks


def classify(host):
    def star(v, mask):
        return sum(host.pair(v, w) for w in bit_indices(mask) if w != v)

    @lru_cache(None)
    def divided(mask):
        ans = []
        for v in bit_indices(mask):
            start, end = host.edges[v]
            far = {start}
            left = rest = mask ^ (1 << v)
            while True:
                old = len(far)
                for w in bit_indices(rest):
                    if far.intersection(host.edges[w]):
                        far.update(host.edges[w])
                if len(far) == old:
                    break
            assert end not in far
            left = sum(1 << w for w in bit_indices(rest)
                       if far.intersection(host.edges[w]))
            ans.append((v, left, rest ^ left))
        return ans

    def grouped(heads, core):
        """Generate all orientations of the equal pendant cones."""
        k = len(heads)
        b = pop(heads[0][1])
        cost = (host.best[core] + sum(host.best[cone - (1 << v)] for v, cone in heads)
                + k * (pop(core) + b - 1) + k * (k - 1) // 2 * b)
        mask = core + sum(cone for _, cone in heads)
        if cost != host.best[mask]:
            return set()
        choices = [models(core)]
        fixed = 0
        for v, cone in heads:
            fixed |= star(v, cone | core)
            choices.append(models(cone - (1 << v)))
        for (v, left), (w, right) in combinations(heads, 2):
            choices.append((star(v, right), star(w, left)))
        return {fixed + sum(outcome) for outcome in product(*choices)}

    @lru_cache(None)
    def models(mask):
        if not mask:
            return {0}
        result = set()
        by_size = {}
        for v, left, right in divided(mask):
            if host.best[mask] == pop(mask) - 1 + host.best[left] + host.best[right]:
                mid = star(v, mask)
                result.update(mid | a | b for a in models(left) for b in models(right))
            for part in (left, right):
                b = pop(part) + 1
                if 2 <= b and 3 * b <= pop(mask):
                    by_size.setdefault(b, []).append((v, part | (1 << v)))
        # A group of one or two, or of singleton cones, already arises from stars.
        for b, candidates in by_size.items():
            for k in range(3, min(len(candidates), pop(mask) // b) + 1):
                for chosen in combinations(candidates, k):
                    if any(a & c for (_, a), (_, c) in combinations(chosen, 2)):
                        continue
                    core = mask ^ sum(cone for _, cone in chosen)
                    assert host.connected[core]
                    result.update(grouped(chosen, core))
        return result

    mask = host.universe
    crossings = [host.internal[mask] ^ host.internal[left] ^ host.internal[right]
                 for v, left, right in divided(mask)]
    all_minimal = minimal_saturated(host)
    assert all(max(pop(h & c) for c in crossings) >= host.r - 1 for h in all_minimal)
    optimum = min(map(pop, all_minimal))
    assert optimum == host.best[mask]
    extremal = {h for h in all_minimal if pop(h) == optimum}
    assert extremal == models(mask), host.edges
    stars = [star(v, mask) for v in range(host.r)]
    no_star = sum(not any(h & m == m for m in stars) for h in extremal)
    return len(all_minimal), len(extremal), no_star


if __name__ == "__main__":
    print("taxa,hosts,minimal_saturated,optimal_saturated,optimal_without_universal_vertex")
    for n, trees in hosts(9):
        counts = [classify(Host(tree)) for tree in trees]
        print(n, len(trees), *map(sum, zip(*counts)), sep=",")

