"""Verify the saved Lean sources, local reports and contribution links offline."""
import hashlib
import json
from pathlib import Path
import verify

HERE=Path(__file__).resolve().parent
def check(condition, label):
    if not condition:
        raise SystemExit("Check failed for " + label)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    sums={}
    for line in (HERE/'SHA256SUMS').read_text().splitlines():
        value, fn=line.split('  ',1)
        check(fn not in sums and '..' not in Path(fn).parts and not Path(fn).is_absolute(),fn)
        check(digest(HERE/fn)==value,fn)
        sums[fn]=value
    check(set(verify.UNITS.values())|{'verify.py','check_package.py','checked.json','local-verdicts.json','README.md','LICENSE','NOTICE'}==set(sums),'manifest coverage')
    verify.validate_source()
    data=json.loads((HERE/'checked.json').read_text())
    check(data.get('success') is True and data['sha256']==verify.DIGEST,'recorded hashes')
    check(data['formal_conjectures']==verify.FCREV and data['mathlib']==verify.MLREV,'dependencies')
    names=set()
    for k,fn in verify.UNITS.items():
        src=verify.region(k)
        check(data['staged'][k]['sha256']==hashlib.sha256(src.encode()).hexdigest(),k)
        check(data['compile_'+k]['exit']==data['kernel_'+k]['exit']==0,k)
        for name in verify.declarations(src):
            check(name not in names,name)
            names.add(name)
    required={'OMA.R_Erdos774_erdos_774_R2.main','OMA.selection774','OMA.counting774','OMA.solution','Review774.raw'}
    if 'Uniform774' in verify.UNITS:
        required|={'Uniform774.quantitative','Uniform774.manuscript','Uniform774.uniform','Uniform774.abelian_group'}
    check(required<=names and names==set(data['axioms']) and data['audit']['exit']==0,'coverage')
    for name,items in data['axioms'].items():
        check(set(items)<=verify.SAFE,name)
    local=json.loads((HERE/'local-verdicts.json').read_text())
    check(local['local'] is True and local['formal_conjectures']==verify.FCREV,'checker')
    sources={k for k in sums if k.startswith(('proofs/','reductions/'))}
    check(set(local['checks'])==sources,'checker file list')
    for fn,verdict in local['checks'].items():
        d=verdict['result']
        check(verdict['sha256']==sums[fn] and d['file']==fn and d['ok'] and not d['errors'],fn)
        check(d['verdict']=='accepted' and d['polarity']=='proof' and 'OMA guard: ok' in d['log'],fn)
        if fn.startswith('proofs/'):
            check(d['prerequisite']=='reductions/Erdos774.erdos_774.R2.lean',fn)
            check(d['target']=='OMA.R_Erdos774_erdos_774_R2.'+fn.split('.')[-2],fn)
    print(f"Verified {len(sums)} files, {len(sources)} local verdicts, {len(verify.UNITS)} kernel replay records and {len(names)} axiom reports.")
    print("For a fresh build, run verify.py with the pinned Formal Conjectures checkout.")
if __name__=='__main__':
    main()
