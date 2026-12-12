"""Offline verification of three fixed eight-prime support certificates."""
import json
from functools import cache
from math import isqrt, prod
from pathlib import Path

EXPECTED = {
    (5, 7, 11, 13, 17, 19, 73, 83): (5, 5, 4, 4, 3, 3, 2, 2),
    (5, 7, 11, 13, 17, 19, 43, 439): (7, 7, 7, 6, 6, 6, 4, 2),
    (5, 7, 11, 13, 17, 19, 43, 431): None,
}


def require(condition, context):
    if not condition:
        raise ValueError(context)


@cache
def sigma_factor(p, e):
    return (p**(e+1) - 1) // (p-1)


def sigma(primes, exponents):
    return prod(sigma_factor(p, e) for p, e in zip(primes, exponents))


def proper_divisor_certificate(n, excess, terms):
    # These terms are removed from the complete set of proper divisors.
    return (len(terms) == len(set(terms))
            and all(type(d) is int and 0 < d < n and n % d == 0 for d in terms)
            and sum(terms) == excess)


def subtract_orthant(box, vector):
    """Partition box minus {x : x[i] >= vector[i] for every i}."""
    lower, upper = box
    if any(hi is not None and hi < v for hi, v in zip(upper, vector)):
        yield box
        return
    # Slice by the first coordinate that fails the orthant's lower bound.
    remaining_lower = list(lower)
    for i, v in enumerate(vector):
        if remaining_lower[i] < v:
            cap = upper[:i] + (v-1,) + upper[i+1:]
            yield tuple(remaining_lower), cap
            remaining_lower[i] = v


@cache
def corner_factor(p, e):
    if e is None:
        return p, p-1
    return sigma_factor(p, e), p**e


def deficient_corner(primes, corner):
    factors = [corner_factor(p, e) for p, e in zip(primes, corner)]
    return prod(num for num, _ in factors) < 2*prod(den for _, den in factors)


def verify_support(row):
    primes = tuple(row["primes"])
    require(primes in EXPECTED, f"unexpected support {primes}")
    for p in primes:
        require(p >= 2 and all(p % d for d in range(2, isqrt(p) + 1)), f"composite {p}")
    reconstructed = row["reconstructed"]
    reconstructed = None if reconstructed is None else tuple(reconstructed)
    require(reconstructed == EXPECTED[primes], "unexpected reconstructed exponent vector")
    vectors = set()
    term_count = 0
    for exponents, terms in row["cases"]:
        exponents = tuple(exponents)
        require(len(exponents) == len(primes) and all(type(e) is int and e >= 1 for e in exponents),
                f"invalid exponents {exponents}")
        require(exponents not in vectors, f"duplicate exponent vector {exponents}")
        vectors.add(exponents)
        n = prod(p**e for p, e in zip(primes, exponents))
        excess = sigma(primes, exponents) - 2*n
        require(excess > 0, f"not abundant {primes} {exponents}")
        for i, p in enumerate(primes):
            immediate = exponents[:i] + (exponents[i]-1,) + exponents[i+1:]
            require(sigma(primes, immediate) < 2*(n//p),
                    f"nondeficient immediate divisor {primes} {exponents} / {p}")
        require(proper_divisor_certificate(n, excess, terms),
                f"bad semiperfect certificate {primes} {exponents}")
        term_count += len(terms)
    if reconstructed is not None:
        require(reconstructed in vectors, f"missing reconstructed vector {primes}")

    boxes = [((1,) * len(primes), (None,) * len(primes))]
    for vector in sorted(vectors):
        boxes = [part for box in boxes for part in subtract_orthant(box, vector)]
    for _, upper in boxes:
        require(deficient_corner(primes, upper), f"uncovered corner {primes} {upper}")
    print(f"{primes}: {len(vectors)} primitive abundant, {len(vectors)} semiperfect, "
          f"{len(boxes)} deficient box corners, {term_count} certificate terms")
    return len(vectors), len(boxes)


def main():
    data = json.loads(Path(__file__).with_name("manifest.json").read_text())
    supports = [tuple(row["primes"]) for row in data]
    require(len(supports) == len(EXPECTED) and set(supports) == set(EXPECTED),
            "manifest must contain each requested support exactly once")
    counts = [verify_support(row) for row in data]
    print(f"PASS: {sum(n for n, _ in counts)} primitive and semiperfect, "
          f"{sum(b for _, b in counts)} deficient box corners across {len(counts)} supports")


if __name__ == "__main__":
    main()
