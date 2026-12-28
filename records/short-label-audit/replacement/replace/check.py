"""Review the saved extension proof, independently recomputing orbit and pool totals."""
from collections import Counter
import hashlib
from itertools import permutations, combinations, product
from math import comb
from pathlib import Path
import sys

D = Path(__file__).resolve().parents[1]
def require(ok, what):
    if not ok:
        raise ValueError(what)

def integrity():
    files = set()
    for t in (D/"REPLACE-SHA256SUMS").read_text().splitlines():
        sha, name = t.split("  ")
        f = (D/name).resolve()
        require(D in f.parents and name not in files and f.is_file(), "file list")
        files.add(name)
        require(hashlib.sha256(f.read_bytes()).hexdigest()==sha, "changed input "+name)
    for p in ("replace/choose.cpp","replace/fast.cpp","replace/expand.cpp","replace/expand7.cpp",
              "replace/check.py","replace/README.md","symmetry/graph.hpp","symmetry/review.hpp",
              "logs/expand-all.txt","logs/expand7-all.txt","logs/replace-offline.txt",
              "logs/replace-seven-offline.txt","audit/controls.txt","proof/yeung20.txt"):
        require(p in files,"omitted "+p)
    print("PASS evidence integrity",len(files),"files",flush=True)

def transforms(words):
    for p in permutations("0123"):
        trans = str.maketrans("0123","".join(p))
        for direction in (1,-1):
            yield tuple(word[::direction].translate(trans) for word in words)

def cycle_masks(perm):
    seen = set()
    for j in range(20):
        if j in seen:
            continue
        block = 0
        while j not in seen:
            seen.add(j)
            block |= 1 << j
            j = perm[j]
        yield block

def admissible(x,y):
    # For equal lengths, a cheaper-than-five alignment can have at most
    # two gaps in each word. Zero gaps permit four differences, a gap
    # per word permits two, and two per word permit none.
    if sum(a==b for a,b in zip(x,y))>=3:
        return False
    for u,v in ((x,y),(y,x)):
        fixed = [a==b for a,b in zip(u,v)]
        full = sum(fixed)
        shifted = -10
        for i in range(1,7):
            shifted = max(shifted, full - fixed[i-1]) + (u[i-1]==v[i]) - fixed[i]
            if shifted >= 4:
                return False
    return deleted[x].isdisjoint(deleted[y])

def dp(x,y):
    prev = list(range(8))
    for i,a in enumerate(x,1):
        cur=[i]
        for j,b in enumerate(y,1):
            cur.append(min(cur[-1]+1,prev[j]+1,prev[j-1]+(a!=b)))
        prev=cur
    return prev[-1]

def polynomial(cycles, mask):
    # Fixed subsets of the available 20 positions are unions of cycles.
    counts=[1]+[0]*20
    for c in cycles:
        if c & mask == c:
            t = c.bit_count()
            for j in range(20,t-1,-1):
                counts[j] += counts[j-t]
    return counts

def census(words):
    require(len(words)==len(set(words))==20,"reference size")
    require(all(dp(s,t)>=5 and admissible(s,t) for s,t in combinations(words,2)),"reference distance")
    sym = [tuple(words.index(w) for w in g) for g in transforms(words) if set(g)==set(words)]
    require(len(sym)==len(set(sym))==4,"stabilizer")
    counts = Counter()
    for k,w in enumerate(deleted):
        if w in words:
            continue
        mask=0
        for j,x in enumerate(words):
            b = admissible(x,w)
            if k%107==0:
                require(b==(dp(x,w)>=5),"mixed alignment comparison")
            if b:
                mask |= 1<<j
        counts[mask]+=1
    require(sum(counts.values())==16364,"external universe")
    totals=[0]*21
    candidates=[0]*21
    for perm in sym:
        cycles=list(cycle_masks(perm))
        first=polynomial(cycles,(1<<20)-1)
        for k in range(21):
            totals[k]+=first[k]
        for mask,n in counts.items():
            q=polynomial(cycles,mask)
            for k in range(7,21):
                candidates[k]+=n*q[k]
    require(all(x%4==0 for x in totals+candidates),"orbit sums are integral")
    require(candidates[20]==0,"compatible outsider")
    return [(a//4,b//4) for a,b in zip(totals,candidates)]

def log(name):
    return (D/"logs"/(name+".txt")).read_text().splitlines()

def pairs(line):
    t=line.split()[1:]
    require(len(t)%2==0 and len(set(t[::2]))==len(t)//2,"columns")
    return {k:int(v) for k,v in zip(t[::2],t[1::2])}

def check_primary(records,censuses,controls,kmin):
    twenty = kmin==8
    require(records[:3]==["image sha256:4f0772b85aab8f3efea6a209f4aea6e1240a1676079dd946745cdba4dd39b9d5",
                           "No network, one CPU, 2 GiB, read-only mounts, timeout 600 seconds",
                           "DP row representatives 715 graph size 83133372"],"sandbox or compatibility graph")
    seen = {}
    found = []
    for s in records:
        require(not s.startswith(("HIT","CAPPED")),"unexpected larger set or incomplete run")
        if s.startswith("class "):
            require(s.startswith("class 20 "),"different class size")
            found.append(tuple(s.split()[2:]))
        if s.startswith("END "):
            a=pairs(s)
            f,k=a["family"],a["retained"]
            require((f,k) not in seen and f in {0,1} and kmin<=k<=20,"root key")
            count,total=censuses[f][k]
            require(a["total"]==comb(20,k),"subset count")
            require(a["index"]==a["branches"]==count,"orbit count")
            require(a["possible"]==total and 0<=a["max"]<=total,"available words")
            require(0<=a["live"]<=count and a["live"]<=a["nodes"],"node count")
            require(a["accepted"]==a["classes"]==(f+1 if twenty else 0),"unexpected result")
            seen[f,k]=a
    require(len(seen)==2*(21-kmin),"missing stage")
    require(found==(controls if twenty else []),"unexpected solution")
    require(records[-1]==("COMPLETE 2 2" if twenty else "COMPLETE 0 0"),"missing final status")
    return seen

def crosscheck(rows,records,k):
    require(records[0]=="directed 166266744 degree 8473..12393" and records[-1]=="PASS all representatives",
            "secondary graph or status")
    ends=[pairs(s) for s in records if s.startswith("END ")]
    require(len(ends)==2 and not any(t.startswith("different") for t in records),"alternative totals")
    for f,rec in enumerate(ends):
        p=rows[f,k]
        extra=12 if k==8 else 0
        require(rec["sample"]==f and rec["all"]==rec["subsets"]==comb(20,k),"coverage")
        require(rec["anchors"]==p["branches"],"cross-check roots")
        require(rec["peak"]==p["max"]+extra and rec["pool"]==p["possible"]+extra*p["branches"],"cross-check pools")
        require(rec["total"]==rec["expected"]==(p["branches"] if k==8 else 0),"secondary completion count")
        require(rec["alternatives"]==0 and rec["visits"]>=p["live"],"alternatives")
        print("PASS size",k,"reference",f,"subsets",p["total"],"orbits",p["branches"],"outside candidates",p["possible"])

def main():
    global deleted
    integrity()
    controls=[tuple(s.split()) for s in (D/"audit/controls.txt").read_text().splitlines()]
    require(len(controls)==2,"two reference sets")
    public=[s for s in (D/"proof/yeung20.txt").read_text().splitlines() if s and not s.startswith("#")]
    require(min(tuple(sorted(t)) for t in transforms(public))==controls[0],"published set")
    images={tuple(sorted(t)) for w in controls for t in transforms(w)}
    require(len(images)==24 and all(min(tuple(sorted(v)) for v in transforms(w))==w for w in controls),
            "class representatives")
    print("Distinct pair intersection counts",sorted(Counter(len(set(x)&set(y)) for x,y in combinations(images,2)).items()))
    deleted={"".join(w):set(combinations("".join(w),5)) for w in product("0123",repeat=7)}
    censuses=[census(w) for w in controls]
    print("PASS independent orbit sums of all roots and all candidate pools",flush=True)
    a=check_primary(log("replace-offline"),censuses,controls,8)
    b=check_primary(log("replace-seven-offline"),censuses,controls,7)
    for key,item in a.items():
        require(item["max"]==b[key]["max"],"independent primary pool maxima")
    crosscheck(a,log("expand-all"),8)
    crosscheck(b,log("expand7-all"),7)
    edited=log("expand-all")
    edited[-2]=edited[-2].replace("alternatives 0","alternatives 1")
    try:
        crosscheck(a,edited,8)
    except ValueError:
        pass
    else:
        raise ValueError("corruption test failed")
    print("PASS uniqueness from eight and exclusion from seven")

if __name__=="__main__":
    main()
