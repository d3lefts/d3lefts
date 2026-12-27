import pathlib,re,subprocess,sys
p=pathlib.Path('src'); built=set()
pathlib.Path('build').mkdir(exist_ok=True)
pathlib.Path('receipts').mkdir(exist_ok=True)
def build(name):
 if name in built:return
 f=p/(name+'.lean')
 for line in f.read_text().splitlines():
  if line.startswith('import '):
   for imp in line[7:].split():
    if (p/(imp+'.lean')).exists():build(imp)
 target=pathlib.Path('build')/(name+'.olean')
 if target.exists() and target.stat().st_mtime >= f.stat().st_mtime and all(target.stat().st_mtime >= (pathlib.Path('build')/(imp+'.olean')).stat().st_mtime for line in f.read_text().splitlines() if line.startswith('import ') for imp in line[7:].split() if (p/(imp+'.lean')).exists()):
  built.add(name);return
 print('BUILD',name,flush=True)
 with open('receipts/'+name+'-new.log','w') as log:
  r=subprocess.run(['./lean-run','-o',str(target),str(f)],stdout=log,stderr=subprocess.STDOUT)
 if r.returncode: print(open('receipts/'+name+'-new.log').read(),flush=True);sys.exit(r.returncode)
 text=pathlib.Path('receipts/'+name+'-new.log').read_text()
 if 'sorryAx' in text or 'error:' in text: raise RuntimeError('failed axiom/error gate: '+name)
 text=pathlib.Path('receipts/'+name+'-new.log').read_text()
 if 'sorryAx' in text or 'error:' in text: raise RuntimeError('failed axiom/error gate: '+name)
 built.add(name)
for n in sys.argv[1:] or sorted(f.stem for f in p.glob('*.lean')):build(n)
