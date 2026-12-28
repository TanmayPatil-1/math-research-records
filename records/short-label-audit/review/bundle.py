"""Reproducible source bundles. Component manifests are checked before merging."""
import hashlib
from pathlib import Path
from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED

ROOT=Path(__file__).resolve().parents[1]
def sha(data):
    return hashlib.sha256(data).hexdigest()
def require(value,why):
    if not value:raise ValueError(why)

class Bundle:
    def __init__(self):
        self.contents={}
    def put(self,name,data):
        path=(ROOT/name).resolve()
        require(path.is_relative_to(ROOT) and path.relative_to(ROOT).as_posix()==name,"path "+name)
        require(self.contents.get(name,data)==data,"conflict "+name)
        self.contents[name]=data
    def add(self,name):
        self.put(name,(ROOT/name).read_bytes())
    def include(self,manifest):
        self.add(manifest)
        folder=Path(manifest).parent
        seen=set()
        for line in self.contents[manifest].decode().splitlines():
            digest,path=line.split("  ",1)
            rel=(folder/path).as_posix()
            require(rel not in seen,"duplicate "+rel)
            seen.add(rel)
            self.add(rel)
            require(digest==sha(self.contents[rel]),"mismatch "+rel)
    def group(self,folder,files):
        for name in files.split():
            self.add((Path(folder)/name).as_posix())
    def finish(self,index,title):
        require(index not in self.contents,"manifest collision")
        raw="".join(sha(b)+"  "+name+"\n" for name,b in sorted(self.contents.items())).encode()
        self.put(index,raw)
        (ROOT/index).write_bytes(raw)
        target=ROOT/(title+".zip")
        with ZipFile(target,"w") as z:
            for name,data in sorted(self.contents.items()):
                member=ZipInfo(title+"/"+name,(2026,12,28,0,0,0))
                member.create_system=3
                member.external_attr=0o100644<<16
                z.writestr(member,data,compress_type=ZIP_DEFLATED,compresslevel=9)
        with ZipFile(target) as z:
            require(not z.testzip() and len(z.namelist())==len(self.contents),"ZIP contents")
            for name,raw in self.contents.items():
                require(z.read(title+"/"+name)==raw,"wrong archive member "+name)
        digest=sha(target.read_bytes())
        target.with_suffix(".zip.sha256").write_text(digest+"  "+target.name+"\n")
        print(target.name,len(self.contents),"files",target.stat().st_size,"bytes",digest)
