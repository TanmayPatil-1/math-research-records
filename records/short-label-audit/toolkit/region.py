#!/usr/bin/env python3
"""Identify a modulo-four coset containing a supplied pool of seven-symbol tokens."""
from itertools import combinations, permutations, product
from pathlib import Path
import argparse
import hashlib
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
import codebook

DIGITS="0123"
# SHA-256 of the reviewed family table, relative to the release.
TABLE_HASH="5a20a194ed862e80a49cdb1845f139c5e4a3689509198320f14d0b7a3b0eeaf2"

def load():
    b=(HERE/"regions.json").read_bytes()
    if hashlib.sha256(b).hexdigest()!=TABLE_HASH:
        raise ValueError("region table changed")
    rows=json.loads(b)
    if len(rows)!=304 or len({tuple(r[:3]) for r in rows})!=304:
        raise ValueError("incomplete region table")
    return rows

def space(extra):
    """Return the 512 systematic points as tuples."""
    def eval4(v,x):
        return (2*x[-1]*(v//256)+sum(x[j]*((v>>(2*j))&3) for j in range(4)))%4
    return {(*x[:4],*(eval4(v,x) for v in extra))
            for x in product(range(4),range(4),range(4),range(4),range(2))}

def span(rows):
    group={(0,)*7}
    for row in rows:
        if row in group:
            continue
        group={tuple((a+k*b)%4 for a,b in zip(prev,row)) for prev in group for k in range(4)}
        if len(group)>512:return None
    return group

def projection(word,axes):
    return tuple(word[j] for j in axes)

def neg(x):
    return x^((x&85)<<1)

def transform(group,records):
    # Read four independent projected coordinates, with two possible
    # lifts of each four-tuple. Record every column and sign we change.
    by_key={tuple(r[:3]):i for i,r in enumerate(records)}
    for axes in combinations(range(7),4):
        projected={}
        kernel=None
        for w in sorted(group):
            p=projection(w,axes)
            if p==(0,0,0,0) and any(w):kernel=w
            projected[p]=w
        if len(projected)!=256:continue
        if kernel is None or set(kernel)!={0,2}:raise RuntimeError("invalid kernel")
        other=[j for j in range(7) if j not in axes]
        lifts=[projected[tuple(int(i==j) for j in range(4))] for i in range(4)]
        for perm in permutations(range(4)):
            basis=[axes[i] for i in perm]
            for signs in product((1,-1),repeat=4):
                cols={j:128*kernel[j]+sum(((lifts[i][j]*s)%4)<<(2*k)
                          for k,(i,s) in enumerate(zip(perm,signs))) for j in other}
                for j,x in cols.items():
                    if x<256:continue
                    for a,s in ((x,1),(neg(x),-1)):
                        # Change the fifth input bit by a parity function
                        # of the first four inputs. This is a change of
                        # generators, with no effect on the set of words.
                        adjust=a&170
                        tail=[]
                        for k,z in cols.items():
                            if k==j:continue
                            if z>=256:z^=adjust
                            tail.append((z,k,1) if z<neg(z) else (neg(z),k,-1))
                        tail.sort()
                        key=(a^adjust,tail[0][0],tail[1][0])
                        if key not in by_key:continue
                        order=[*basis,j,tail[0][1],tail[1][1]]
                        multipliers=[*signs,s,tail[0][2],tail[1][2]]
                        target=space(key)
                        actual={tuple((w[m]*q)%4 for m,q in zip(order,multipliers)) for w in group}
                        if actual!=target or len(target)!=512:
                            raise RuntimeError("incorrect change of coordinates")
                        return by_key[key],order,multipliers
    raise RuntimeError("eligible case absent from the table")

def inspect(words,alphabet="0123",tables=None):
    words=codebook.book(words,alphabet)
    data=[tuple(alphabet.index(x) for x in w) for w in words]
    report={"alphabet":alphabet,"input_size":len(words),"scope":"supplied_pool",
            "target":21,"status":"undecided"}
    def result(status,reason,**kw):
        return dict(report,status=status,rule=reason,**kw)
    if len(words)>512:return result("undecided","over_512")
    origin=data[0]
    g=span(tuple((a-b)%4 for a,b in zip(w,origin)) for w in data)
    if g is None:return result("undecided","over_512")
    report.update(coset_size=len(g),origin=words[0])
    if len(g)<512:return result("prune","order_at_most_256")
    n_parities=len({tuple(x%2 for x in w) for w in g})
    if n_parities<11:return result("prune","too_few_parities",parities=n_parities)
    for j in range(7):
        if len({w[j] for w in g})<=2:
            return result("prune","two_symbol_column",position=j)
    for axes in combinations(range(7),3):
        count=len({projection(w,axes) for w in g})
        if count<21:
            return result("prune","small_projection",positions=list(axes),size=count)
    if tables is None:tables=load()
    i,order,signs=transform(g,tables)
    a,b,c,status=tables[i]
    maps=["".join(str((v-origin[j])*s%4) for v in range(4)) for j,s in zip(order,signs)]
    if status not in ("inequality","exhaustion","open"):raise ValueError("invalid status")
    decision="undecided" if status=="open" else "prune"
    return result(decision,status,family=i,columns=[a,b,c],read_positions=order,maps=maps)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("file",type=Path,nargs="?")
    p.add_argument("--alphabet",default="0123")
    p.add_argument("--make-pool",type=int,metavar="ID")
    args=p.parse_args()
    try:
        tab=load()
        if args.make_pool is not None:
            if args.file is not None or not 0<=args.make_pool<len(tab):
                raise ValueError("supply a single ID in 0..303 and no file")
            letters=codebook.alphabet(args.alphabet)
            answer=["".join(letters[x] for x in w) for w in sorted(space(tab[args.make_pool][:3]))]
        elif args.file is None:
            raise ValueError("supply a JSON array of words or --make-pool ID")
        else:
            answer=inspect(codebook.strict_json(args.file),args.alphabet,tab)
        print(json.dumps(answer,indent=2,sort_keys=True))
        return 0
    except (ValueError,OSError) as e:
        print("Invalid input —",e,file=sys.stderr)
        return 2
if __name__=="__main__":sys.exit(main())
