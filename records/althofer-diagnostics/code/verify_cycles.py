"""INDEPENDENT verifier (implementation #2): deliberately different code path —
repeated halving in a while loop instead of lowbit division. Recomputes each
cycle step by step and checks closure."""

def step(X, n):
    m = X * n + 1
    v = 0
    while m % 2 == 0:
        m //= 2
        v += 1
    return m, v

def verify_cycle(X, cyc):
    print(f"X={X}, claimed cycle (in orbit order): {cyc}")
    for i, n in enumerate(cyc):
        nxt, v = step(X, n)
        expect = cyc[(i + 1) % len(cyc)]
        status = "OK" if nxt == expect else f"MISMATCH (got {nxt})"
        print(f"  {n} -> {X}*{n}+1 = {X*n+1} = 2^{v} * {nxt}  [{status}]")
        assert nxt == expect
    print("  cycle CLOSED and verified.\n")

verify_cycle(5, [13, 33, 83])
verify_cycle(5, [17, 43, 27])
verify_cycle(5, [1, 3])   # trivial cycle containing 1
# Fixed-point classification spot-checks: T_X(1)=1 iff X = 2^j - 1
for X in (7, 15, 31, 63):
    nxt, v = step(X, 1)
    print(f"X={X}: T(1) = {nxt} (v2={v}) -> fixed point at 1: {nxt == 1}")
for X in (5, 9, 11, 13):
    nxt, v = step(X, 1)
    print(f"X={X}: T(1) = {nxt} (v2={v}) -> fixed point at 1: {nxt == 1}")
