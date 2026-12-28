"""Build the reproducible, passive PDF attachment in the TeX build directory."""
from pathlib import Path
from hashlib import sha256
import zipfile,sys
name='NIGHTFALL_Volume_I_R4_Companion.zip'
def contents(root):
    files=[p for tree in ['verify','research','paper'] for p in (root/tree).rglob('*') if p.is_file()]
    files.extend(sorted(root.glob('*-register.json')))
    files.extend([root/x for x in ['requirements.txt','compare.py','verify.sh','index_pages.py','build.sh',
                 'RESEARCH.md','audit_revision.py','audit_revision.log','coverage.csv','graph.csv','INPUTS.sha256','evidence_kit.py','READ_FIRST.md']])
    assert all(not p.is_symlink() and p.suffix not in ('.pyc','.pdf','.zip') and not p.name.startswith('.') for p in files)
    data={f.relative_to(root).as_posix():f.read_bytes() for f in sorted(files)}
    data['SHA256SUMS']=''.join(sha256(v).hexdigest()+'  '+k+'\n' for k,v in data.items()).encode()
    return data
def build(directory):
    out=directory/name
    with zipfile.ZipFile(out,'w') as z:
        for k,v in contents(Path(__file__).resolve().parent).items():
            info=zipfile.ZipInfo(k,(2026,12,28,0,0,0))
            info.create_system=3
            info.external_attr=0o100644<<16
            z.writestr(info,v,zipfile.ZIP_STORED)
    digest=sha256(out.read_bytes()).hexdigest()
    (directory/'checkid.tex').write_text(r'\def\kitdigest{'+digest+'}\n')
    print('PDF companion SHA-256',digest)
if __name__=='__main__':
    build(Path(sys.argv[1]))
