"""Independent check of template-codes.txt and the three weighted recurrences.

Only the standard library is needed. The optional expansion test constructs the
first few full covers, with no missing ordered pairs.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import permutations
from math import log2
from pathlib import Path

@dataclass
class Frame:
    order: list
    e: object
    rows: dict
    groups: dict
    blocks: list

def read(filename="template-codes.txt"):
    for raw in Path(__file__).with_name(filename).read_text().split("TEMPLATE ")[1:]:
        lines=raw.strip().splitlines()
        idx,e=lines[0].split()
        order,rows,groups,blocks=[],{},{},[]
        for x,line in enumerate(lines[1:]):
            mode,o,i,after=line.split()
            order.append(x)
            if after!='.':
                order.extend(after)
            rows[x]=(set(o),set(i))
            groups[x]=int(mode[0]=='R')
            if mode[1]=='+':
                blocks.append((x,x+1))
            elif mode[1]=='-':
                assert (x-1,x) in blocks
            else:
                assert mode[1]=='*'
        assert [x for pair in blocks for x in pair]==sorted(set(x for pair in blocks for x in pair))
        yield int(idx),Frame(order,e,rows,groups,blocks)

def check(f):
    assert len(set(f.order))==len(f.order)
    loc={x:k for k,x in enumerate(f.order)}
    hubs=set(f.order)-set(f.rows)
    assert f.e in hubs
    stream=f.order[loc[f.e]+1:]+f.order[:loc[f.e]]
    flags=[f.groups[x] for x in stream if x in f.rows]
    assert flags==sorted(flags) and {0,1}==set(flags)
    assert set(f.rows)<=set(f.order)
    for x,(o,i) in f.rows.items():
        assert not o&i and (o|i)<=hubs
        assert f.e in (o if f.groups[x] else i)
    witnesses={}
    n=len(f.order)
    for x,y in permutations(f.rows,2):
        options=f.rows[x][0]&f.rows[y][1]
        for h in options:
            if 0<(loc[h]-loc[x])%n<(loc[y]-loc[x])%n:
                witnesses[x,y]=h
                break
        else:
            assert (x,y) in f.blocks,(x,y)
    return witnesses

def align(index,f):
    exponent=lambda x:sum(map(len,f.rows[x]))+index*f.groups[x]
    doubled={x for b in f.blocks for x in b}
    yield from ((3,exponent(x),x,False) for x in f.rows if x not in doubled)
    for x,y in f.blocks:
        a,b=exponent(x)-1,exponent(y)-1
        assert abs(a-b)<=2
        yield abs(a-b),min(a,b),x,a>b

def matrix(templates):
    mat=[[Counter() for j in range(4)] for i in range(3)]
    for i,f in templates.items():
        for j,d,_,_ in align(i,f):
            mat[i][j][d]+=1
    assert mat==[[Counter(x) for x in row] for row in (
        ([3,4,6,8],[6,7,8,8],[3,7],[]),
        ([5,6,6],[4,5],[3,5],[]),
        ([],[3,6],[4,5],[5,8,8,8]),
    )]
    return mat

def fixed(mat,t):
    a=[[F(i==j)-sum(v*t**k for k,v in entry.items()) for j,entry in enumerate(row)] for i,row in enumerate(mat)]
    for i in range(3):
        a[i]=[x/a[i][i] for x in a[i]]
        for j in range(3):
            if i!=j:
                a[j]=[y-a[j][i]*x for x,y in zip(a[i],a[j])]
    return [-row[-1] for row in a]

def root(mat,lower=655,upper=656):
    D=10**20
    a,b=lower*D//1000,upper*D//1000
    assert fixed(mat,F(a,D))[0]<1<fixed(mat,F(b,D))[0]
    while b-a>1:
        c=(a+b)//2
        if fixed(mat,F(c,D))[0]<1:a=c
        else:b=c
    print(a,'< 10^20 q <',b)
    print('gamma ≈',-1/log2(a/D))
    print('fixed weights ≈',list(map(float,fixed(mat,F(a,D)))))
    for c in [a,b]:
        v=fixed(mat,F(c,D))
        assert all(x>0 for x in v)
        assert (v[0]-1)*(2*c-a-b)>0

def base():
    return Frame([0,'a',1,'e'],'e',{0:({'a'},{'e'}),1:({'e'},{'a'})},{0:0,1:1},[])

def expand(index,f,previous):
    witnesses=check(f)
    result=Frame([],f.e,{}, {}, [])
    # Replace each of the two active positions separately. Place intervening
    # child hubs after all child prefix leaves and before the old gap.
    changes={}
    for j,d,x,reverse in align(index,f):
        if j==3:
            changes[x]=[x]
            result.rows[x]=f.rows[x]
            result.groups[x]=f.groups[x]
            continue
        y=x+1
        h=witnesses[y,x]
        child=previous[j]
        loc=child.order.index(child.e)
        stream=child.order[loc+1:]+child.order[:loc]
        if reverse:
            stream=stream[::-1]
        def name(z):
            return h if z==child.e else (x,z)
        def group(z):
            return int(child.groups[z]!=reverse)
        split=next(k for k,z in enumerate(stream) if z in child.rows and group(z))
        changes[x]=list(map(name,stream[:split]))
        changes[y]=list(map(name,stream[split:]))
        for z,pair in child.rows.items():
            old=y if group(z) else x
            if reverse:
                pair=pair[::-1]
            result.groups[name(z)]=f.groups[old]
            outgoing,incoming=[set(map(name,role)) for role in pair]
            # First coordinate always holds outgoing hubs.
            result.rows[name(z)]=(outgoing|f.rows[old][0],incoming|f.rows[old][1])
            total=sum(map(len,result.rows[name(z)]))+index*f.groups[old]
            assert total==d+sum(map(len,child.rows[z]))+j*child.groups[z]
    for z in f.order:
        result.order.extend(changes.get(z,[z]))
    check(result)
    return result

if __name__=='__main__':
    templates=dict(read())
    for i,f in templates.items():
        witness=check(f)
        print('Template',i,'verified',len(witness),'ordered pairs')
        print('Reverse hubs', ''.join(witness[y,x] for x,y in f.blocks))
    root(matrix(templates))
    covers=[base()]*3
    for k in range(3):
        covers=[expand(i,f,covers) for i,f in templates.items()]
        print('Step',k+1,'full verified covers',list(len(f.rows) for f in covers))
