"""Exact bounded certificate for v3=6, v5=4, vP=128, all other odd bases simple."""
from fractions import Fraction as Q
from math import isqrt, prod

P = 25_893_760_589
B = 10_000
fixed = {73, 37, 19, 313, 157, 79, 257, 43, 11}
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def valuation(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e

assert all(prime(p) for p in fixed | {P})
D, rem = divmod(P**128 + 1, 514)
assert rem == 0 and D % 3 == 2 and D % 2 and D % 5 and D % P
# Each odd divisor prime r of D has ord_r(P)=256.
assert all(D % r for r in range(257, B + 1, 256))
assert (3**6+1, 74, 38, 20) == (2*5*73, 2*37, 2*19, 4*5)
assert (5**4+1, 314, 158, 80) == (2*313, 2*157, 2*79, 16*5)
assert (258, 44, 12) == (6*43, 4*11, 4*3)
fixed_out = [P**128+1, 3**6+1, 5**4+1] + [p+1 for p in fixed]
fixed_imports = [sum(valuation(x, p) for x in fixed_out) for p in [2,3,5,P]]
assert fixed_imports == [18,2,3,0]
fixed_ratio = Q(730,729)*Q(626,625)*prod(Q(p+1,p) for p in fixed)
assert fixed_ratio == Q(800,729)*Q(128,125)*Q(288,257)
# The reserved D-root is above B. In the whole free set the budgets are (4,1).
small_budget = (3,1)

spf = list(range(B+1))
for p in range(2, isqrt(B)+1):
    if spf[p] == p:
        for n in range(p*p, B+1, p):
            if spf[n] == n:
                spf[n] = p

def factors(n):
    f = {}
    while n > 1:
        p = spf[n]
        f[p] = f.get(p, 0) + 1
        n //= p
    return f

# closure[p] contains all simple primes forced by p, including p itself.
closure = {}
for p in range(7, B):
    if spf[p] != p or p in fixed:
        continue
    nodes = {p}
    for r,e in factors(p+1).items():
        if r <= 5:
            continue
        if e != 1 or r not in closure or not nodes.isdisjoint(closure[r]):
            break
        nodes.update(closure[r])
    else:
        cost = tuple(sum(valuation(r+1, h) for r in nodes) for h in (3,5))
        if all(x <= y for x,y in zip(cost, small_budget)):
            closure[p] = nodes

# A given terminal label lies on one path of the actual forest.
terminals = {p for p, nodes in closure.items() if nodes == {p}}
label = {p:min(nodes & terminals) for p,nodes in closure.items()}
choices = {t:{(0,0):Q(1)} for t in terminals}
for p, nodes in closure.items():
    t = label[p]
    part = [r for r in nodes if label[r] == t]
    cost = tuple(sum(valuation(r+1,h) for r in part) for h in (3,5))
    value = prod(Q(r+1,r) for r in part)
    choices[t][cost] = max(value, choices[t].get(cost, 0))

best = {(0,0):Q(1)}
for t in sorted(terminals):
    nxt = {}
    for (a,b),x in best.items():
        for (i,j),y in choices[t].items():
            key = (a+i,b+j)
            if key[0] <= small_budget[0] and key[1] <= small_budget[1]:
                nxt[key] = max(nxt.get(key,0), x*y)
    best = nxt
small = max(best.values())
# Endpoints with P imports, a small child, or only 2,3,5 in p+1.
endpoint_sum = Q(128,2*P-1) + Q(len(terminals),B) + Q(2*(4+1)*(1+1),B)
s = Q(2*B-1,B-1)*endpoint_sum
assert 0 < s < 1
upper = small/(1-s)
lower = 2/((1+Q(1,2**17))*(1+Q(1,P**128))*fixed_ratio)
assert upper < Q(1504011,10**6) < Q(1588198,10**6) < lower

def floor12(x):
    return x.numerator*10**12 // x.denominator

print("fixed imports [v2,v3,v5,vP]:", fixed_imports)
print("cutoff, closures, terminals:", B,len(closure),len(terminals))
print("small part <=", small)
print("reciprocal sum of large primes <=", s)
print("upper ceiling, lower floor, gap floor, each scaled by 10^12:",
      -floor12(-upper), floor12(lower), floor12(lower-upper))
