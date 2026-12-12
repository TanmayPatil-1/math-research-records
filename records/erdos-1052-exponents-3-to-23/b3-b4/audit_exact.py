from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import isqrt
import numpy as np

P = 25893760589
D = (P**128 + 1) // 514
B = 10**7
RD = 10**8
USED = {7, 11, 43, 257, 313, 157, 79, 41}

def ceildiv(a, b):
    return (a+b-1)//b

def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))

assert prime(P) and 514*D == P**128+1 and D % 6 == 5
assert pow(2, D-1, D) != 1
# Any prime divisor of D is > 256 by order 256. Exclude prime powers.
for k in range(2, (D.bit_length()-1)//8+1):
    if not prime(k):
        continue
    lo, hi = 1, 1 << ceildiv(D.bit_length(), k)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**k <= D:
            lo = mid
        else:
            hi = mid
    assert lo**k < D < hi**k
assert all(D % r for r in range(257, RD+1, 256))
print('D has at least two distinct roots, all above 100000000.', flush=True)

spf = np.arange(B+1, dtype=np.int32)
for p in range(2, isqrt(B)+1):
    if spf[p] == p:
        sl = spf[p*p::p]
        np.minimum(sl, p, out=sl)

def factors(n):
    out = {}
    while n > 1:
        p = int(spf[n])
        out[p] = out.get(p, 0)+1
        n //= p
    return out

closures = {}
for x in range(7, B, 6):
    if spf[x] != x or x in USED:
        continue
    fs = factors(x+1)
    nodes, fives, weight, value = {x}, fs.get(5, 0), fs[2], F(x+1, x)
    for p, e in fs.items():
        if p in (2, 5):
            continue
        if e != 1 or p not in closures:
            break
        child, f, w, v = closures[p]
        if not nodes.isdisjoint(child):
            break
        nodes.update(child)
        fives += f
        weight += w
        value *= v
    else:
        if fives <= 2:
            closures[x] = (frozenset(nodes), fives, weight, value)

groups = {i: [t for t,c in closures.items() if c[1] == i] for i in range(3)}
zero = groups[0]
zero_masks = {x: sum(1 << i for i,t in enumerate(zero)
                    if closures[x][0] & closures[t][0]) for x in closures}
values = [closures[t][3] for t in zero]

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

@lru_cache(None)
def maximum_zero(mask):
    if mask == 0:
        return F(1), ()
    i = max(bits(mask), key=lambda i: (mask & zero_masks[zero[i]]).bit_count())
    without = maximum_zero(mask ^ (1 << i))
    v, ts = maximum_zero(mask & ~zero_masks[zero[i]])
    with_i = (v*values[i], ts+(zero[i],))
    return max(without, with_i)

full = (1 << len(zero))-1
M0, top0 = maximum_zero(full)
M2, top2 = M0, top0
families = 1
for selected in [(t,) for t in groups[1]+groups[2]] + list(combinations(groups[1], 2)):
    if len(selected) == 2 and closures[selected[0]][0] & closures[selected[1]][0]:
        continue
    families += 1
    mask, value = full, F(1)
    for t in selected:
        mask &= ~zero_masks[t]
        value *= closures[t][3]
    v, ts = maximum_zero(mask)
    M2, top2 = max((M2, top2), (value*v, ts+selected))
print('Closure counts', [len(groups[i]) for i in range(3)])
print('Exact packing families:', families, 'zero subproblems:', maximum_zero.cache_info().currsize)
print('M0 =', M0, 'tops =', sorted(top0))
print('M2 =', M2, 'tops =', sorted(top2))

assert prime(1213) and pow(2,2426,P) == P-1 and pow(2,2,P) != P-1
direct = 2**2426+1
Q, rem = divmod(direct, 5*P)
assert rem == 0 and Q % 3 == 2 and Q % 5 and Q % P

I = 12
windows = []
for v in (1,2,3):
    for X in range(60*I):
        E = 2**X*3*5**(3-v)
        if 288*E < P**I < 514*E and 2**(17+X) < 5**v*P**I < 2**(18+X):
            windows.append((v,3-v,X))
assert 288*2**(60*I)>P**I and windows == [(1,2,400),(3,0,405)]
print('I=12 windows (V25,Z,X):', windows)

lam = F(2*B-1,B-1)
def reciprocal_forms(constants):
    acc = F(0)
    for c in constants:
        a = 1
        while 2**a*c-1 < B:
            a += 1
        acc += F(2,2**a*c-1)
    return acc

s0 = lam*(F(12,2*P-1)+reciprocal_forms([1])+F(len(zero),B))
s2 = lam*(F(128,2*P-1)+reciprocal_forms([1,3,5,15,25,75])+F(len(closures),B))
H3 = F(32,27)
assert H3 == F(28,27)*F(8,7) == F(82,81)*F(42,41)*F(8,7)
H5 = F(128,125)
assert H5 == F(626,625)*F(314,313)*F(158,157)*F(80,79)
fix = F(288,257)
assert fix == F(258,257)*F(44,43)*F(12,11)
need0 = F(5*P**12,2**417)/(1+F(1,2**418))
need2 = 2/((1+F(1,4))*(1+F(1,P**128))*H3*H5*fix)
for label, s, M, need in [('I=12, V25=1',s0,M0,need0),('all imports',s2,M2,need2)]:
    assert 0 <= s < 1
    bound = M/(1-s)
    gap = need-bound
    assert gap > 0
    print(label, 'upper ceiling scaled by 10^12:', ceildiv(10**12*bound.numerator,bound.denominator),
          'required floor scaled by 10^12:', 10**12*need.numerator//need.denominator,
          'gap floor scaled by 10^12:', 10**12*gap.numerator//gap.denominator)
target = F(514*2**405*3,P**12)/(1+F(1,P**128))
bound = M0*(1+F(1,B))**405
gap = target-bound
assert gap > 0
print('I=12, V25=3 T-only gap floor scaled by 10^12:', 10**12*gap.numerator//gap.denominator)
