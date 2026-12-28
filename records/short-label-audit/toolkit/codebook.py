#!/usr/bin/env python3
"""Check, search or decode seven-character tokens over a four-symbol alphabet."""
from __future__ import annotations

import argparse
from collections import Counter
from itertools import combinations, permutations, product
import json
from pathlib import Path
import sys

DIGITS = "0123"
TARGET = 21
RETAINED = 7
# Fixed representatives from the separately verified extension search.
REFERENCES = (
    ("0001112 0013233 0133120 0222202 0330032 1022031 1102322 1110003 1221123 1333313 2000020 2112210 2223330 2231011 2311302 3003301 3111131 3200213 3320100 3332221").split(),
    ("0001100 0020031 0110222 0233133 0303012 1032323 1113003 1122111 1200020 1311132 2011311 2121230 2202213 2223322 2332000 3022202 3133310 3210101 3300333 3331221").split(),
)

# Published 30-word six-character example. See insert/README.md.
PARENTS = "000333 001011 003122 013210 020202 021130 032231 033003 102301 110100 111222 112033 122112 123320 130021 131313 200220 201103 212121 220311 222000 223233 230132 303030 310012 311331 321023 331200 332322 333111".split()


def alphabet(symbols):
    if type(symbols) is not str or len(symbols) != 4 or len(set(symbols)) != 4:
        raise ValueError("supply four distinct symbols")
    if not symbols.isascii() or not symbols.isalnum():
        raise ValueError("use ASCII letters or digits for the alphabet")
    return symbols


def book(words, symbols=DIGITS, *, allow_empty=False):
    alphabet(symbols)
    if type(words) is not list or (not allow_empty and not words):
        raise ValueError("expected a nonempty JSON array of seven-character words")
    seen = set()
    for n, w in enumerate(words):
        if type(w) is not str or len(w) != 7 or any(c not in symbols for c in w):
            raise ValueError(f"invalid word at index {n}")
        if w in seen:
            raise ValueError(f"duplicate word at index {n}")
        seen.add(w)
    return list(words)


def distance(left, right):
    """Unit Levenshtein distance, independent of both short-string implementations below."""
    dp = list(range(len(right) + 1))
    for i, a in enumerate(left, 1):
        row = [i]
        for j, b in enumerate(right, 1):
            row.append(min(dp[j] + 1, row[-1] + 1, dp[j-1] + (a != b)))
        dp = row
    return dp[-1]


def alignments(a, b):
    """Minimize over increasing pairs of survivor subsequences of equal length."""
    def survivors(w, k):
        return {"".join(s) for s in combinations(w, k)}

    best = max(len(a), len(b))
    for k in range(min(len(a), len(b)), -1, -1):
        gaps = len(a) + len(b) - 2*k
        if gaps >= best:
            break
        xs, ys = survivors(a, k), survivors(b, k)
        if not xs.isdisjoint(ys):
            return gaps
        for x in xs:
            for y in ys:
                v = gaps
                for j in range(k):
                    v += int(x[j] != y[j])
                    if v >= best:
                        break
                best = min(best, v)
                if best == gaps + 1:
                    return best
    return best


def pair_report(words):
    counts = Counter()
    conflicts = []
    for i, j in combinations(range(len(words)), 2):
        a, b = words[i], words[j]
        d = distance(a, b)
        if d != alignments(a, b):
            raise RuntimeError(f"the two calculations disagree for indices {i}, {j}")
        counts[d] += 1
        if d < 5:
            conflicts.append([i, j, d])
    return {"size": len(words), "pairs": sum(counts.values()),
            "minimum": min(counts, default=None), "histogram": dict(sorted(counts.items())),
            "conflicts": conflicts, "valid": not conflicts,
            "meets_21_target": not conflicts and len(words) >= TARGET}


def changes(w, symbols):
    """All strings exactly one edit away. Duplicate paths are harmless."""
    for i, c in enumerate(w):
        yield w[:i] + w[i+1:]
        for v in symbols:
            if v != c:
                yield w[:i] + v + w[i+1:]
    for i in range(len(w) + 1):
        for v in symbols:
            yield w[:i] + v + w[i:]


class Decoder:
    """A bounded-distance decoder. Unknown outside two edits, no nearest fallback."""
    def __init__(self, words, symbols=DIGITS):
        self.symbols = alphabet(symbols)
        self.words = tuple(book(words, symbols))
        # Check separation first, to avoid building any index for a bad code.
        for i, j in combinations(range(len(self.words)), 2):
            if distance(self.words[i], self.words[j]) < 5:
                raise ValueError(f"unsafe decoder, words at indices {i} and {j} are too close")
        self.table = {}
        for i, w in enumerate(self.words):
            layer = {w}
            reached = set()
            for d in range(3):
                for key in layer:
                    if key in self.table:
                        raise RuntimeError("intersecting decoding balls")
                    self.table[key] = (i, d)
                reached.update(layer)
                if d < 2:
                    layer = {s for v in layer for s in changes(v, symbols)} - reached

    def decode(self, token):
        if type(token) is not str or any(c not in self.symbols for c in token):
            raise ValueError("received token contains a symbol outside the alphabet")
        value = self.table.get(token)
        if value is None:
            return {"received": token, "status": "outside", "index": None, "word": None, "edits": None}
        i, d = value
        return {"received": token, "status": "exact" if d == 0 else "corrected",
                "index": i, "word": self.words[i], "edits": d}


def numeric(words, symbols):
    table = str.maketrans(symbols, DIGITS)
    return [int(w.translate(table), 4) for w in words]


def binary_basis(values):
    basis = {}
    for v in values[1:]:
        x = v ^ values[0]
        while x:
            j = x.bit_length() - 1
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
    return [basis[j] for j in sorted(basis, reverse=True)]


def packed(x):
    return "".join(DIGITS[(x >> k) & 3] for k in range(12, -1, -2))


def field_times(x, k):
    # Bit planes of a + b*z, with z^2 = 1 + z. z*(a + b*z) = b + (a+b)*z.
    if k == 0:
        return 0
    if k == 1:
        return x
    a, b = x & 0x1555, (x >> 1) & 0x1555
    y = b | ((a ^ b) << 1)
    return y if k == 2 else x ^ y


def conjugate(x, bits):
    # Squaring a+b*z adds b to a in each selected column.
    return x ^ ((x >> 1) & bits)


def field_basis(values, mask):
    pivots = {}
    for v in values[1:]:
        x = conjugate(v ^ values[0], mask)
        while x:
            j = (x.bit_length() - 1) // 2
            t = (x >> (2*j)) & 3
            if j not in pivots:
                pivots[j] = field_times(x, (0, 1, 3, 2)[t])
                break
            x ^= field_times(pivots[j], t)
        if len(pivots) == 7:
            break
    return [pivots[j] for j in sorted(pivots, reverse=True)]


def field_profile(values):
    if not values:
        return None
    counts = Counter()
    best = None
    # The complementary choice is a simultaneous field automorphism.
    # Keep the first coordinate unconjugated.
    for flags in range(64):
        selected = [i for i in range(1, 7) if flags & (1 << (i-1))]
        bits = sum(1 << (2*(6-i)) for i in selected)
        rows = field_basis(values, bits)
        counts[len(rows)] += 1
        if best is None or len(rows) < best["rank"]:
            best = {"rank": len(rows), "conjugate_positions": selected,
                    "origin": packed(conjugate(values[0], bits)), "basis": [packed(w) for w in rows]}
    best["rank_counts"] = dict(sorted(counts.items()))
    return best


def cyclic_order(rows, cutoff=16384):
    """Order of the additive subgroup in (Z/4)^7 spanned by packed rows.

    Select a basis modulo two. The even part is generated by doubles of
    its lifts and by the remaining rows after subtracting lifts.
    """
    low = 0x1555
    basis = {}
    even = {}
    for x in rows:
        while x & low:
            j = (x & low).bit_length()-1
            if j not in basis:
                basis[j] = x ^ ((x & low) << 1)  # additive inverse
                x = (x & low) << 1
                break
            y = basis[j]
            x = x ^ y ^ ((x & y & low) << 1)
        while x:
            j = x.bit_length()-1
            if j not in even:
                even[j] = x
                break
            x ^= even[j]
        if 1 << (len(basis)+len(even)) > cutoff:
            return cutoff+1
    return 1 << (len(basis)+len(even))


def mod4_profile(values, *, small_only=False, cap=256):
    """Try independent relabelings modulo the eight maps x -> +/- x + b."""
    if not values or (small_only and len(values) > cap):
        return None
    tables = ((0,1,2,3), (0,2,1,3), (0,1,3,2))
    options = []
    for j in range(12, -1, -2):
        digits = [((x ^ values[0]) >> j) & 3 for x in values[1:]]
        options.append([tuple(table[v] << j for v in digits) for table in tables])
    best = None
    counts = Counter()
    for choice in product(range(3), repeat=7):
        lifted = zip(*(opt[q] for opt,q in zip(options,choice)))
        order = cyclic_order(map(sum,lifted), cap if small_only else 16384)
        if small_only and order > cap:
            continue
        counts[order] += 1
        if best is None or order < best["order"]:
            maps = []
            for digit, q in zip(packed(values[0]),choice):
                maps.append("".join(str(tables[q][v ^ int(digit)]) for v in range(4)))
            best = {"order":order, "digit_maps":maps}
            if small_only:
                return best
    if best is not None:
        best["order_counts"] = dict(sorted(counts.items()))
    return best


def overlap(words, symbols):
    """Maximum nonidentity overlap. Permutation maps symbols to the reported string."""
    original = set(words)
    best = None
    for p in permutations(symbols):
        rename = "".join(p)
        table = str.maketrans(symbols, rename)
        for step in (1, -1):
            if rename == symbols and step == 1:
                continue
            matched = sorted(original & {w[::step].translate(table) for w in words})
            if best is None or len(matched) > best["count"]:
                best = {"count": len(matched), "map_to": rename,
                        "reverse": step < 0, "intersection": matched}
    return best


def structure(words, symbols):
    if not words:
        return {}
    values = numeric(words, symbols)
    basis = binary_basis(values)
    return {"binary": {"rank": len(basis), "origin": packed(values[0]),
                       "basis": [packed(v) for v in basis]},
            "field": field_profile(values), "mod4": mod4_profile(values),
            "overlap": overlap(words, symbols)}


def audit(words, symbols=DIGITS):
    words = book(words, symbols)
    info = pair_report(words)
    return {**info, "alphabet": symbols, "structure": structure(words, symbols)}


def retained(core, symbols, usable=None):
    """Prove that the branch must retain too much of one fixed reference set."""
    if usable is None and len(core) < RETAINED:
        return None
    locked = set(core)
    pool = set(usable or [])
    for family, words in enumerate(REFERENCES):
        for p in permutations(symbols):
            out = "".join(p)
            table = str.maketrans(DIGITS, out)
            for direction in (1, -1):
                ref = {w[::direction].translate(table) for w in words}
                fixed = sorted(locked & ref)
                lower = len(fixed)
                if usable is not None:
                    lower += max(0, TARGET - len(core) - len(pool - ref))
                if lower >= RETAINED:
                    return {"rule": "retained_reference", "reference": family,
                            "map_0123_to": out, "reverse": direction < 0,
                            "intersection": fixed, "required_in_solution": lower}
    return None


def insertion_rule(core, symbols, usable=None):
    """At most fourteen children of one transformed parent set can enter a size-21 code."""
    if usable is None and len(core) < 15:
        return None
    locked, pool = set(core), set(usable or [])
    if len(pool) > 660 + TARGET - 15 and len(core) < 15:
        # At least seven options then lie outside any 660-word region.
        return None
    seen = set()
    for p in permutations(symbols):
        out = "".join(p)
        rename = str.maketrans(DIGITS, out)
        for step in (1, -1):
            parents = frozenset(w[::step].translate(rename) for w in PARENTS)
            if parents in seen:
                continue
            seen.add(parents)
            def deletion(w):
                return next((j for j in range(7) if w[:j] + w[j+1:] in parents), None)
            fixed = []
            for w in sorted(locked):
                j = deletion(w)
                if j is not None:
                    fixed.append({"word":w, "delete_at":j, "parent":w[:j] + w[j+1:]})
            lower = len(fixed)
            if usable is not None and lower < 15:
                outside = 0
                limit = TARGET - len(core) + lower - 15
                for w in pool:
                    if deletion(w) is None:
                        outside += 1
                        if outside > limit:
                            break
                if outside > limit:
                    continue
                lower += max(0, TARGET - len(core) - outside)
            if lower >= 15:
                return {"rule":"insertion_children", "map_0123_to":out, "reverse":step < 0,
                        "fixed_children":fixed, "required_in_solution":lower}
    return None


def structural_rules(core, symbols):
    """Return only obstructions witnessed by the core, independent of the pool."""
    values = numeric(core, symbols)
    if len(core) >= 18:
        witness = overlap(core, symbols)
        if witness["count"] >= 18:
            return {"rule": "overlap_at_least_18", **witness}
    for k, bound in ((19, 6), (17, 5)):
        for ids in combinations(range(len(values)), k):
            part = [values[i] for i in ids]
            basis = binary_basis(part)
            if len(basis) <= bound:
                return {"rule": f"{k}_in_binary_{bound}", "indices": list(ids),
                        "rank": len(basis), "origin": packed(part[0]),
                        "basis": [packed(x) for x in basis]}
    if len(core) == 20:
        profile = field_profile(values)
        if profile["rank"] <= 4:
            return {"rule": "20_in_field_4", **profile}
    match = retained(core, symbols)
    if match:
        return match
    lifted = insertion_rule(core, symbols)
    if lifted:
        return lifted
    for ids in combinations(range(len(values)), 19):
        small = mod4_profile([values[i] for i in ids], small_only=True)
        if small:
            return {"rule": "19_in_mod4_256", "indices": list(ids), **small}
    return None


def screen(branch, symbols=DIGITS):
    if type(branch) is not dict or "core" not in branch or set(branch) - {"core", "pool"}:
        raise ValueError("branch needs core and optionally pool")
    core = book(branch["core"], symbols, allow_empty=True)
    if len(core) > TARGET:
        raise ValueError("screen supports at most 21 core words")
    pool = book(branch["pool"], symbols, allow_empty=True) if "pool" in branch else None
    if pool is not None and not set(pool).isdisjoint(core):
        raise ValueError("core and pool must be disjoint")
    report = {"size": len(core), "target": TARGET, "alphabet": symbols}
    def stop(rule, scope="all_words", **extra):
        return dict(report, status="prune", scope=scope, rule=rule, **extra)
    for i, j in combinations(range(len(core)), 2):
        d = distance(core[i], core[j])
        if d < 5:
            return stop("conflict", indices=[i, j], edits=d)
    # Direct evidence takes precedence over every structural theorem.
    if len(core) == TARGET:
        if not pair_report(core)["meets_21_target"]:
            raise RuntimeError("failed second distance check")
        return dict(report, status="valid_21")
    reason = structural_rules(core, symbols)
    if reason:
        return stop(**reason)
    if pool is not None:
        usable = [w for w in pool if all(distance(w, v) >= 5 for v in core)]
        report["usable"] = len(usable)
        if len(usable) + len(core) < TARGET:
            return stop("insufficient_pool", "supplied_pool")
        values = numeric(core + usable, symbols)
        basis = binary_basis(values)
        if len(basis) <= 7:
            return stop("pool_in_binary_7", "supplied_pool", rank=len(basis),
                        origin=packed(values[0]), basis=[packed(x) for x in basis])
        field = field_profile(values)
        if field["rank"] <= 4:
            return stop("pool_in_field_4", "supplied_pool", **field)
        reason = retained(core, symbols, usable)
        if reason:
            return stop(scope="supplied_pool", **reason)
        lifted = insertion_rule(core, symbols, usable)
        if lifted:
            return stop(scope="supplied_pool", **lifted)
        small = mod4_profile(values, small_only=True, cap=512)
        if small:
            rule = "pool_in_mod4_256" if small["order"] <= 256 else "pool_in_mod4_512"
            return stop(rule, "supplied_pool", **small)
        combined = core + usable
        if len(combined) <= 24:
            witness = overlap(combined, symbols)
            guaranteed = witness["count"] - 2*(len(combined) - TARGET)
            if guaranteed >= 18:
                return stop("forced_overlap", "supplied_pool", lower_bound=guaranteed, **witness)
    return dict(report, status="undecided")


def additions(words, symbols=DIGITS):
    words = book(words, symbols)
    for x, y in combinations(words, 2):
        if distance(x, y) < 5:
            raise ValueError("core contains a conflicting pair")
    universe = map("".join, product(symbols, repeat=7))
    return [w for w in universe if all(distance(w, x) >= 5 for x in words)]


def strict_json(path):
    def object_hook(pairs):
        obj = {}
        for key, value in pairs:
            if key in obj:
                raise ValueError("duplicate JSON property")
            obj[key] = value
        return obj
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=object_hook)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("audit", "screen", "decode", "additions"))
    p.add_argument("file", type=Path)
    p.add_argument("tokens", nargs="*")
    p.add_argument("--alphabet", default=DIGITS)
    args = p.parse_args()
    try:
        data = strict_json(args.file)
        if args.action != "decode" and args.tokens:
            raise ValueError("unexpected token arguments")
        if args.action == "decode":
            if not args.tokens:
                raise ValueError("supply at least one token")
            decoder = Decoder(data, args.alphabet)
            result = [decoder.decode(token) for token in args.tokens]
        elif args.action == "screen":
            result = screen(data, args.alphabet)
        elif args.action == "additions":
            result = additions(data, args.alphabet)
        else:
            result = audit(data, args.alphabet)
        print(json.dumps(result, sort_keys=True, indent=2))
        if args.action == "audit" and not result["valid"]:
            return 1
        if args.action == "decode" and any(x["status"] == "outside" for x in result):
            return 1
        return 0
    except (OSError, ValueError) as exc:
        print(f"Invalid input — {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
