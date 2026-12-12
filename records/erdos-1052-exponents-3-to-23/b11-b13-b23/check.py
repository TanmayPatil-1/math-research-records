from collections import Counter
from fractions import Fraction as Q
from math import isqrt, prod

P = 25893760589
D, rem = divmod(P**128 + 1, 514)
assert rem == 0 and D % 2 == 1 and D % 3 == 2 and D % 5 and D % P
B = 10000
assert all(D % r for r in range(257, B+1, 256))

def factor(n):
    out = Counter()
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] += 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] += 1
    return out

assert factor(P) == {P: 1}
spf = list(range(B+1))
for p in range(2,isqrt(B)+1):
    if spf[p] == p:
        for n in range(p*p,B+1,p):
            if spf[n] == n:
                spf[n] = p

def small_factor(n):
    out = Counter()
    while n > 1:
        q = spf[n]
        out[q] += 1
        n //= q
    return out

def fixed_data(b):
    todo = [(5,5**4+1),(P,514),(3,3**b+1)]
    fixed = {}
    imports = Counter()
    trace = []
    for parent, value in todo:
        f = factor(value)
        trace.append((parent, sorted(f.items())))
        for q,e in f.items():
            if q in (2,3,5,P):
                imports[q] += e
                continue
            if q in fixed or e != 1:
                return trace, (q, fixed.get(q), parent), fixed, imports
            fixed[q] = parent
            todo.append((q,q+1))
    return trace, None, fixed, imports

def small_bound(fixed, cap3, cap5):
    closures, labels, tables = {}, {}, {}
    def costs(nodes):
        return tuple(sum(small_factor(p+1)[q] for p in nodes) for q in (3,5))
    for p in range(7,B,2):
        if spf[p] != p or p in fixed:
            continue
        nodes = {p}
        for q,e in small_factor(p+1).items():
            if q <= 5:
                continue
            if e != 1 or q not in closures or nodes & closures[q]:
                break
            nodes |= closures[q]
        else:
            a,b = costs(nodes)
            if a > cap3 or b > cap5:
                continue
            closures[p] = nodes
            if len(nodes) == 1:
                labels[p] = p
                tables[p] = {(0,0):(Q(1),())}
            else:
                labels[p] = min(labels[q] for q in nodes if q != p)
            tag = labels[p]
            part = tuple(sorted(q for q in nodes if labels[q] == tag))
            value = prod(Q(q+1,q) for q in part)
            key = costs(part)
            if value > tables[tag].get(key,(0,()))[0]:
                tables[tag][key] = value,part
    dp = {(0,0):(Q(1),())}
    for choices in tables.values():
        nxt = {}
        for (a,b),(x,ps) in dp.items():
            for (i,j),(y,qs) in choices.items():
                k = (a+i,b+j)
                if k[0] <= cap3 and k[1] <= cap5 and x*y > nxt.get(k,(0,()))[0]:
                    nxt[k] = x*y,ps+qs
        dp = nxt
    return len(closures), len(tables), max(dp.values())

def floor12(x):
    return x.numerator*10**12//x.denominator

for b in (11,13,23):
    trace, duplicate, fixed, imports = fixed_data(b)
    print("b", b, "trace", trace)
    if duplicate:
        print("duplicate simple prime and its two parents",duplicate)
        assert b == 23 and duplicate == (79,23535794707,157)
        continue
    used = tuple(imports[q] for q in (2,3,5,P))
    print("fixed imports", used)
    m0 = used[0]-1
    h3,h5,hp = b-used[1],4-used[2],128-used[3]
    assert min(h3-1,h5,hp,m0) >= 0
    count, leaves, (small,witness) = small_bound(fixed,h3-1,h5)
    tail = Q(2*B-1,B-1)*(Q(hp,2*P-1)+Q(leaves+2*(h3+1)*(h5+1),B))
    fixed_ratio = Q(3**b+1,3**b)*Q(626,625)*Q(P**128+1,P**128)*prod(Q(p+1,p) for p in fixed)
    lower = 2/(fixed_ratio*(1+Q(1,2**m0)))
    assert 0 < tail < 1
    upper = small/(1-tail)
    assert upper < lower
    print("closures, leaves, small",count,leaves,small)
    print("tail reciprocal bound",tail)
    print("upper ceil, required floor, gap floor (scaled 10^12)",-floor12(-upper),floor12(lower),floor12(lower-upper))


