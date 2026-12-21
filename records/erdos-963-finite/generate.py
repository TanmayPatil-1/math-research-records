"""Reproduce all generated Lean proof files, with no external data or dependencies.

This is a certificate producer. The Lean verifier checks every cut, including the
starting mask. The generated files use ordinary Lean branch lemmas between cuts.
"""
from pathlib import Path
from time import process_time
import sys

A = [i for i in range(1,92) if i not in (80,84,85,89,90)]
root = (86,8,sum(1<<i for i in A),1<<512)
leaf = 4700
limit = 510000

def children(f,k,c,p):
    x = c.bit_length()-1
    r = c ^ (1<<x)
    q = p | (p << x) | (p >> x)
    return ((f-1,k,r,p),(f-1,k-1,r & ~(q >> 512),q))

def tree(f,k,c,p):
    # Count each non-empty state once. Keep only nodes above the leaf cutoff.
    assert k > 0
    if not c:
        return (0,None)
    assert f > 0
    x = c.bit_length()-1
    r = c ^ (1<<x)
    q = p | (p << x) | (p >> x)
    a = tree(f-1,k,r,p)
    b = tree(f-1,k-1,r & ~(q >> 512),q)
    n = a[0]+b[0]+1
    return (n,(a,b) if n > leaf else None)

options = """
namespace Eight
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

"""
names = []
part_code = []
upper_code = []
serial=0
work=0
totals=[]

def pack(t): return ' '.join(map(str,t))

def theorem(t,name,proof,public):
    vis = '' if public else 'private '
    return f'{vis}theorem {name} : scan {pack(t)} = true := {proof}\n'

def flush():
    global work
    if not part_code:return
    code = 'import EightBase\n'+options+''.join(part_code)+'\nend Eight\n'
    name = f'EightPart{len(names):04}'
    names.append(name)
    Path(name+'.lean').write_text(code)
    totals.append((name,work,len(part_code)))
    work=0
    part_code.clear()

def emit(t,st,public=False,root_node=False):
    global serial,work
    n,sub=st
    if n>limit:
        a,b=children(*t)
        l=emit(a,sub[0],True)
        r=emit(b,sub[1],True)
        dst=upper_code
    else:
        if public:
            if n+work>limit: flush()
            work+=n
        dst=part_code
        if sub is not None:
            a,b=children(*t)
            l=emit(a,sub[0])
            r=emit(b,sub[1])
    serial+=1
    name='certificate' if root_node else f'cut{serial}'
    if sub is None:
        proof='by decide +kernel'
    else:
        f,k,c,p=t
        proof=f'branch {f-1} {k-1} {c} {p} {l} {r}'
    dst.append(theorem(t,name,proof,root_node or (n<=limit and public)))
    return name

def main():
    assert __debug__
    start=process_time()
    print("generating",len(A),"elements",flush=True)
    st=tree(*root)
    print("nonempty states",st[0],"cpu",round(process_time()-start,2),flush=True)
    assert st[0]==169877203
    emit(root,st,True,True)
    flush()
    Path("EightCertificate.lean").write_text(
        ''.join(f'import {name}\n' for name in names)+options+''.join(upper_code)+'\nend Eight\n')
    assert sum(n for _,n,_ in totals)+len(upper_code)==st[0]
    Path("parts.txt").write_text(''.join(f'{name} {n} {lines}\n' for name,n,lines in totals))
    print(len(names),"modules",serial,"declarations",len(upper_code),"top cuts",flush=True)

if __name__=="__main__": main()
