"""Deterministic standalone source and verification package."""
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED
import hashlib
D=Path(__file__).resolve().parents[1]
NAME="Macedon-03-replacement"
def digest(b):return hashlib.sha256(b).hexdigest()
def main():
    files={}
    for group,names in [
        ("replace","README.md build.sh offline.sh build7.sh offline7.sh crosscheck.sh choose.cpp fast.cpp expand.cpp expand7.cpp check.py pack.py"),
        ("symmetry","graph.hpp review.hpp"),
        ("audit","controls.txt"),
        ("proof","yeung20.txt"),
        ("logs","replace-offline.txt replace-seven-offline.txt expand-all.txt expand7-all.txt")]:
        for name in names.split():
            f=group+"/"+name
            files[f]=(D/f).read_bytes()
    files["REPLACE.md"]=b"# How much of a known code can a new solution keep?\n\nStart with [the proof and reproduction guide](replace/README.md). Run python3 -IB replace/check.py to check the saved evidence.\n"
    (D/"REPLACE.md").write_bytes(files["REPLACE.md"])
    index="".join(digest(b)+"  "+p+"\n" for p,b in sorted(files.items())).encode()
    (D/"REPLACE-SHA256SUMS").write_bytes(index)
    files["REPLACE-SHA256SUMS"]=index
    dest=D/(NAME+".zip")
    with ZipFile(dest,"w") as z:
        for k,v in sorted(files.items()):
            info=ZipInfo(NAME+"/"+k,(2026,12,27,0,0,0))
            info.create_system=3
            info.external_attr=0o100644<<16
            z.writestr(info,v,compress_type=ZIP_DEFLATED,compresslevel=9)
    with ZipFile(dest) as z:
        if z.testzip() or len(z.namelist())!=len(files) or any(z.read(NAME+"/"+k)!=b for k,b in files.items()):
            raise ValueError("wrong ZIP")
    d=digest(dest.read_bytes())
    dest.with_suffix(".zip.sha256").write_text(d+"  "+dest.name+"\n")
    print(d,len(files),dest.name)
if __name__=="__main__":main()
