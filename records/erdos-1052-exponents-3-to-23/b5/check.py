from fractions import Fraction as F
from math import isqrt
P=25893760589
USED={11,31,43,61,79,157,257,313}
def closures_at(B):
    spf=list(range(B+1))
    for p in range(2,isqrt(B)+1):
        if spf[p]==p:
            for k in range(p*p,B+1,p):
                if spf[k]==k: spf[k]=p
    def fac(n):
        out={}
        while n>1:
            p=spf[n]
            out[p]=out.get(p,0)+1
            n//=p
        return out
    cls={}
    for p in range(7,B,2):
        if spf[p]!=p or p in USED: continue
        f=fac(p+1)
        a,b=f.get(3,0),f.get(5,0)
        nodes={p}
        val=F(p+1,p)
        for q,e in f.items():
            if q<=5: continue
            if q not in cls or e!=1: break
            qa,qb,qs,qv=cls[q]
            if nodes & qs: break
            a+=qa
            b+=qb
            nodes |= qs
            val*=qv
        else:
            if a<=2 and b<=3:
                cls[p]=(a,b,nodes,val)
    return cls

def v(n,d):
    a=0
    while n%d==0:
        n//=d
        a+=1
    return a
def grouped(C):
    leaves={p for p,c in C.items() if len(c[2])==1}
    group={p:min(c[2]&leaves) for p,c in C.items()}
    # Each part follows a single chain, since each node in it forces its label.
    best={p:{(0,0):F(1)} for p in leaves}
    for p,c in C.items():
        g=group[p]
        nodes=[x for x in c[2] if group[x]==g]
        a,b=sum(v(x+1,3) for x in nodes),sum(v(x+1,5) for x in nodes)
        f=F(1)
        for x in nodes: f*=F(x+1,x)
        best[g][a,b]=max(best[g].get((a,b),F(0)),f)
    dp={(0,0):F(1)}
    for choices in best.values():
        nd={}
        for (a,b),w in dp.items():
            for (i,j),z in choices.items():
                if a+i<=2 and b+j<=3:
                    tag=(a+i,b+j)
                    nd[tag]=max(nd.get(tag,F(0)),w*z)
        dp=nd
    return len(leaves),dp

def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p)+1))

B=10_000
assert all(map(prime, USED|{P}))
D, rem = divmod(P**128+1,514)
assert rem == 0 and D % 3 == 2 and D % 2 == 1
assert all(D % r for r in range(257,B+1,256))
assert (3**5+1,61+1,31+1) == (4*61,2*31,32)
assert (5**4+1,313+1,157+1,79+1) == (2*313,2*157,2*79,16*5)
assert (257+1,43+1,11+1) == (6*43,4*11,12)
assert sum(v(x,2) for x in (P**128+1,258,44,12,244,62,32,626,314,158,80)) == 21
assert sum(v(x,3) for x in (P**128+1,258,44,12,244,62,32,626,314,158,80)) == 2
assert sum(v(x,5) for x in (P**128+1,258,44,12,244,62,32,626,314,158,80)) == 1
H3 = F(244,243)*F(62,61)*F(32,31)
H5 = F(626,625)*F(314,313)*F(158,157)*F(80,79)
FIX = F(258,257)*F(44,43)*F(12,11)
assert (H3,H5,FIX)==(F(256,243),F(128,125),F(288,257))

C=closures_at(B)
leaf_count,dp=grouped(C)
small=max(dp.values())
s=F(2*B-1,B-1)*(F(leaf_count+32,B)+F(128,2*P-1))
assert 0 <= s < 1
upper=small/(1-s)
required=2/((1+F(1,2**20))*(1+F(1,P**128))*H3*H5*FIX)
gap=required-upper
assert gap > 0
print('cutoff, admissible closures, eligible terminal primes:', B,len(C),leaf_count)
print('small-product upper floor (10^12):', 10**12*small.numerator//small.denominator)
print('joint upper ceiling (10^12):', -(-10**12*upper.numerator//upper.denominator))
print('required lower floor (10^12):', 10**12*required.numerator//required.denominator)
print('gap floor (10^12):', 10**12*gap.numerator//gap.denominator)
