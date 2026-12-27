"""Recreate only the sealed input trees. Existing files must be identical."""
from pathlib import Path,PurePosixPath
from zipfile import ZipFile
import hashlib, stat
root=Path(__file__).resolve().parent
def sha(data):return hashlib.sha256(data).hexdigest()
def ensure(ok,msg):
    if not ok:raise ValueError(msg)
def verify(root):
    count=0
    for line in (root/'SHA256SUMS').read_text().splitlines():
        if not line:continue
        key,f=line.split(maxsplit=1)
        rel=PurePosixPath(f.lstrip('*'))
        ensure(not rel.is_absolute() and '..' not in rel.parts,'invalid path')
        p=root/rel
        ensure(p.resolve().is_relative_to(root.resolve()) and sha(p.read_bytes())==key,str(p))
        count+=1
    print('PASS',root.name,count,'hashes')
if __name__=='__main__':
    if (root/'SHA256SUMS').exists():verify(root)
    arcs=sorted((root/'originals').glob('*.zip'))
    ensure(len(arcs)==5,'missing archives')
    for arc in arcs:
        with ZipFile(arc)as z:
            names={PurePosixPath(a).parts[0] for a in z.namelist()}
            ensure(len(names)==1,'archive layout')
            for info in z.infolist():
                f=PurePosixPath(info.filename)
                ensure(not f.is_absolute() and '..' not in f.parts and not stat.S_ISLNK(info.external_attr>>16),'invalid entry')
                p=root/'inputs'/f
                ensure(p.resolve().is_relative_to(root.resolve()/'inputs'),'invalid path')
                if info.is_dir():continue
                data=z.read(info)
                if p.exists():ensure(data==p.read_bytes(),str(p)+' differs')
                else:
                    p.parent.mkdir(parents=True,exist_ok=True)
                    with p.open('xb')as dst:dst.write(data)
            verify(root/'inputs'/names.pop())
