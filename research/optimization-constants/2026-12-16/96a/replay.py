#!/usr/bin/env python3
"""Rebuild the candidate from pinned data and run both exact graph evaluations."""
import gzip,hashlib,json,pathlib,shutil,sys,tempfile
from fractions import Fraction as Q
here=pathlib.Path(__file__).resolve().parent
p='cert_f6_monotone_ckls_0.3385.json.gz'
alt='independent_audit/independent_f6_audit_verifier.py'
name='candidate.json.gz'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def patch(s,old,new):
    assert s.count(old)==1,old
    return s.replace(old,new,1)
for line in (here/'upstream_SHA256SUMS.txt').read_text().splitlines():
    h,f=line.split()
    assert sha(here/f)==h,f
o=json.load(gzip.open(here/p,'rt'))
patch_data=json.loads((here/'overlay.json').read_text())
stats=json.loads((here/'expected.json').read_text())
o['c']=patch_data['c']
assert Q(*o['c'])==Q(stats['c']) and Q(1,3)<Q(*o['c'])<Q(677,2000)
seen=set()
for j,v in patch_data['replace_b']:
    assert type(j)==type(v)==int and 0<=j<len(o['out_reg_b']) and j not in seen and v!=o['out_reg_b'][j]
    o['out_reg_b'][j]=v;seen.add(j)
assert len(seen)==stats['b_changes']
y=dict(o['lin_f6_nz']);seen=set()
for j,v in patch_data['replace_y6']:
    assert type(j)==type(v)==int and 0<=j<4549 and j not in seen and v>=0 and v!=y.get(j,0)
    if v:y[j]=v
    else:y.pop(j,None)
    seen.add(j)
assert len(seen)==stats['y6_changes']
o['lin_f6_nz']=sorted(y.items())
with tempfile.TemporaryDirectory(prefix='nightfall96a-') as tmp:
    import subprocess
    t=pathlib.Path(tmp); (t/'independent_audit').mkdir()
    shutil.copyfile(here/'f6_basis_graphs.json.gz',t/'f6_basis_graphs.json.gz')
    with gzip.open(t/name,'wt',encoding='utf-8') as f:json.dump(o,f,separators=(',',':'))
    s=(here/'verify_f6_exact.py').read_text()
    s=patch(s,'        F_num  = ','        with open("scan1.json","w") as f: json.dump([A_int,B_int],f)\n        F_num  = ')
    (t/'first.py').write_text(s)
    s=(here/alt).read_text()
    s=patch(s,'        "cert_f6_monotone_ckls_0.3385.json.gz",\n        "cert_f6_monotone_css_0.3387.json.gz",','        "candidate.json.gz",')
    s=patch(s,'        F_true = ','        with open("scan2.json","w") as f: json.dump([[str(x) for x in cert[k]] for k in ("A_true","B_true")],f)\n        F_true = ')
    (t/alt).write_text(s)
    (t/'SHA256SUMS.txt').write_text(''.join(f'{sha(t/f)}  {f}\n' for f in ['f6_basis_graphs.json.gz',name]))
    f1=subprocess.Popen([sys.executable,'first.py',name],cwd=t)
    f2=subprocess.Popen([sys.executable,alt],cwd=t)
    assert (f1.wait(),f2.wait())==(0,0)
    a,b=json.loads((t/'scan1.json').read_text())
    aa,bb=json.loads((t/'scan2.json').read_text())
    den=720*o['D']*Q(*o['beta']).denominator
    assert len(a)==len(b)==len(aa)==len(bb)==6583
    assert all(Q(x,den)==Q(y) for x,y in zip(a,aa,strict=True))
    assert all(Q(x,den)==Q(y) for x,y in zip(b,bb,strict=True))
    root,ri=max((Q(x,-y),i) for i,(x,y) in enumerate(zip(a,b)) if y<0)
    mx,mi=max((Q(x,den)+Q(*o['c'])*Q(y,den),i) for i,(x,y) in enumerate(zip(a,b)))
    mm,bi=max((Q(y,den),i) for i,y in enumerate(b))
    assert (root,ri)==(Q(stats['root']),stats['root_row'])
    assert (mx,mi)==(Q(stats['value_max']),stats['value_max_row'])
    assert (mm,bi)==(Q(stats['slope_max']),stats['slope_max_row'])
    assert mx<0 and mm<0 and Q(*o['c'])>root
    # The exact crossing must fail the strict sign criterion, and lowering it flips that row.
    assert a[ri]+root*b[ri]==0 and a[ri]+(root-Q(1,10**12))*b[ri]>0
    print('PASS: identical exact affine coefficients for 6,583 graphs.')
    print('Strict threshold:',Q(*o['c']),'max row at threshold:',mx,'max slope:',mm)
    print('Negative control:',root,'fails strict negativity on row',ri)
