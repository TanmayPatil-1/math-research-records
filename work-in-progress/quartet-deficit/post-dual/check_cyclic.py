"""Verify the cyclic cover tables without relying on the search implementation."""
from collections import Counter
from math import log2

def check(n,seq,rows,k):
    assert len(seq)==len(set(seq))==2*n
    assert len(rows)==n
    loc={label:i for i,label in enumerate(seq)}
    for x,(out,inc) in rows.items():
        assert not out&inc
        assert not (out|inc)&rows.keys()
        assert (out|inc)<=loc.keys()
        for y,(sends,receives) in rows.items():
            if x==y:continue
            assert any(0<(loc[h]-loc[x])%(2*n)<(loc[y]-loc[x])%(2*n) for h in out&receives)
    counts=Counter(len(out|inc) for out,inc in rows.values())
    expected=Counter([3*k+2]*2)
    for t in range(k):
        expected.update([3*t+4]*3+[3*t+5])
    assert counts==expected
    vertices=[x for x in seq if x in rows]
    for i,x in enumerate(vertices):
        assert ('e' in rows[x][1])==(i<n//2)
        assert ('e' in rows[x][0])==(i>=n//2)

def run(steps):
    seq=['l','h','r','e']
    rows={'l':({'h'},{'e'}),'r':({'e'},{'h'})}
    check(2,seq,rows,0)
    for i in range(1,steps+1):
        u,a,v,b,c,w,d,z=[label+str(i) for label in 'uavbcwdz']
        seq=[u,a,v,b]+seq[:-1]+[c,w,d,z,'e']
        for out,inc in rows.values():
            if 'e' in inc:
                out.update([a,c]);inc.add(b)
            else:
                out.add(c);inc.update([b,d])
        rows[u]=({a,b},{c,'e'})
        rows[v]=({b,c},{a,'e'})
        rows[w]=({d,'e'},{b,c})
        rows[z]=({b,'e'},{a,c,d})
        check(4*i+2,seq,rows,i)
    return seq,rows

if __name__=='__main__':
    seq,rows=run(50)
    print('verified all first 50 steps through',len(rows),'active vertices')
    D=10**18
    a,b=0,D
    while b-a>1:
        t=(a+b)//2
        if t**3*D**2+3*t**4*D+t**5<D**5:
            a=t
        else:
            b=t
    print(a,'< 10^18 q <',b)
    print('gamma ≈',-1/log2(a/D))

