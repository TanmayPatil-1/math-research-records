"""Supplementary finite sanity checks for the proposed argument.
Only the stated cases and numerical inequalities are tested.
"""
from fractions import Fraction as F
from itertools import product, combinations
from hashlib import sha256
from pathlib import Path
import sys
def check(c):
    if not c:
        raise ValueError("check failed")

def constants():
    check( F(3,16)-F(1,4*8)-F(832,32768) >= F(1,8))
    check( 3328 == 256 + 4*768 and 3328 == 4*832)
    check( 2**19 == 32768*16)
    check( 2**24*64 <= 2**32 and (F(65,64))**2 < 2)
    check( 272+2048+512+2**19 <= 2**20)
    check( 128*6+32*8 == 1024)
    check( 4*(2*64+32+32) == 768)
    check( 48*F(4,3) == 64 and 2*8+32 == 48)
    check( F(1,8)+F(1,16) < F(1,2))
    check( 2**(4*64-32)//(32*16) > 3)
    print("Scalar budget and threshold checks passed.")

def recover():
    # Two dissociated triples, one in Z and one in a cyclic group.
    trials = 0
    for A,modulus in (((1,2,4),0),((3,5,1),13)):
        for signs in product((-1,1),repeat=3):
            signed=[s*x for s,x in zip(signs,A)]
            sums=[sum(y for y,f in zip(signed,subset) if f)
                for subset in product((0,1),repeat=3)]
            red=lambda x:x%modulus if modulus else x
            check(len(set(map(red,sums)))==8)
            for flips in product(range(4),repeat=3):
                images=set()
                for labels in product(range(4),repeat=3):
                    columns=[0]*4
                    for c,f,value in zip(labels,flips,signed):
                        columns[c^f]+=value
                    images.add(tuple(map(red,columns)))
                    trials+=1
                check(len(images)==64)
    print("Signed label recovery checked on",trials,"inputs.")

def incidence():
    # All seven nonempty primary sets on three vertices.
    edges=[set(s) for k in range(1,4) for s in combinations(range(3),k)]
    runs=0
    for ws in product((0,1,2,3),repeat=len(edges)):
        loads=[0]*3
        for w,S in zip(ws,edges):
            step=max(0,w-max(loads[i] for i in S))
            for i in S:
                loads[i]+=step
        check(max(loads)<=3 and all(max(loads[i] for i in S)>=w
                           for w,S in zip(ws,edges)))
        runs+=1
    print("Fractional matching update checked on",runs,"weight lists.")

def trees():
    # Permute the two children at any collection of interior nodes.
    seen=0
    for a in range(1,4):
        s=2**a
        nodes=[(depth,j) for depth in range(a) for j in range(2**depth)]
        def contrast(node):
            d,j=node
            scale=2**(a-d-1)
            return [1 if i//scale==2*j else -1 if i//scale==2*j+1 else 0
                    for i in range(s)]
        cols=[contrast(n) for n in nodes]
        check(len(cols)==s-1 and all(sum(c)==0 and any(c) for c in cols))
        check(all(sum(x*y for x,y in zip(c,d))==0 for c,d in combinations(cols,2)))
        poles=set()
        perms=set()
        for switches in product((0,1),repeat=s-1):
            sw=dict(zip(nodes,switches))
            def image(d,j):
                k=0
                for i in range(d):
                    bit=(j>>(d-i-1))&1
                    k=2*k+(bit^sw[(i,j>>(d-i))])
                return k
            perm=tuple(image(a,j) for j in range(s))
            check(sorted(perm)==list(range(s)))
            perms.add(perm)
            v=[0]*(s-1)
            for n,col in zip(nodes,cols):
                d,j=n
                index=nodes.index((d,image(d,j)))
                v[index]=1-2*sw[n]
                check(all(col[i]==v[index]*cols[index][perm[i]] for i in range(s)))
            poles.add(tuple(v))
            seen+=1
        check(len(perms)==len(poles)==2**(s-1))
    print("Tree action and contrast checks passed for",seen,"automorphisms.")

def integrity():
    root=Path(__file__).resolve().parent
    for l in (root/'SHA256SUMS').read_text().splitlines():
        digest,name=l.split('  ',1)
        check(Path(name).name==name and name not in ('','..','.'))
        check(sha256((root/name).read_bytes()).hexdigest()==digest)
    print("Listed file digests match.")

if __name__=='__main__':
    if '--integrity' in sys.argv:
        integrity()
    constants()
    recover()
    incidence()
    trees()
    print("These checks do not verify the full proof.")
