"""Audit every possible received token whose length permits at most two edits."""
from collections import Counter
from functools import lru_cache
import hashlib
from itertools import product
import json
from pathlib import Path
import sys
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from codebook import Decoder, strict_json, audit, additions


def check(value, message):
    if not value:
        raise ValueError(message)


def independent_ball(w, symbols):
    """Walk a prefix tree. A DP state is one column of the alignment table.

    Visit all prefixes down to length nine, including those far outside
    two edits. Caching transitions only avoids repeated column arithmetic.
    """
    @lru_cache(maxsize=None)
    def next_column(v, letter):
        column = [v[0] + 1]
        for i, c in enumerate(w):
            column.append(min(column[i] + 1, v[i+1] + 1, v[i] + (c != letter)))
        return tuple(column)

    def visit(s, column):
        if len(s) >= 5 and column[-1] <= 2:
            yield s, column[-1]
        if len(s) < 9:
            for c in symbols:
                yield from visit(s + c, next_column(column, c))

    yield from visit("", tuple(range(len(w)+1)))


def verify(words, name):
    pair_info = audit(words)
    check(pair_info["minimum"] == 5 and pair_info["pairs"] == 190, "example distances")
    check(not additions(words), "an extra word is possible")
    decoder = Decoder(words)
    expected = {}
    for i, w in enumerate(words):
        for token, d in independent_ball(w, decoder.symbols):
            check(token not in expected, "two possible answers for "+token)
            expected[token] = (i, d)
    check(decoder.table == expected, "table mismatch")
    counts, lengths = Counter(), Counter()
    digest = hashlib.sha256()
    for k in range(5, 10):
        for letters in product(decoder.symbols, repeat=k):
            token = "".join(letters)
            want = expected.get(token)
            result = decoder.decode(token)
            if want is None:
                index, d, word, status = None, None, None, "outside"
            else:
                index, d = want
                word = words[index]
                status = "corrected" if d else "exact"
                lengths[k] += 1
            check(result == {"received": token, "status": status, "index": index,
                             "word": word, "edits": d}, token)
            counts[str(d) if d is not None else "outside"] += 1
            digest.update(f"{token} {index} {d}\n".encode("ascii"))
    check(sum(counts.values()) == sum(4**k for k in range(5,10)) == 349184, "missing tokens")
    check(counts["0"] == 20, "missing code words")
    return {"file": name, "checked": sum(counts.values()), "matched": len(expected),
            "by_distance": dict(counts), "matched_by_length": dict(lengths),
            "sha256": digest.hexdigest(), "wrong_outputs": 0, "compatible_additions": 0,
            "pair_histogram": pair_info["histogram"]}


def main():
    for name in ("published.json", "second.json"):
        print(json.dumps(verify(strict_json(HERE / name), name), sort_keys=True), flush=True)
    print("PASS both codebooks and all received tokens of lengths 5 through 9")


if __name__ == "__main__":
    main()
