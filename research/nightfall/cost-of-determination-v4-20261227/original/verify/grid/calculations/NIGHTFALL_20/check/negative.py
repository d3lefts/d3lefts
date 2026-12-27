"""Reject specific corruptions. Use only temporary files and the public reader."""
import json,tempfile,subprocess,sys
from pathlib import Path
here=Path(__file__).resolve().parent
def test(tag,change,reason):
    obj=json.loads((here/'thresholds.json').read_text())
    change(obj)
    with tempfile.TemporaryDirectory() as d:
        f=Path(d)/'fault.json'
        f.write_text(json.dumps(obj))
        p=subprocess.run([sys.executable,str(here/'verify.py'),str(f)],capture_output=True,text=True)
        if p.returncode!=1 or not p.stderr.rstrip().endswith('ValueError: '+reason):
            raise RuntimeError((tag,p.returncode,p.stderr[-400:]))
        print('PASS rejected',tag,'at',reason)
matrix='matrix test or supported observable input'
test('indefinite envelope',lambda d:d['lower']['envelope']['0'][0].__setitem__(0,-1),matrix)
test('false gap',lambda d:d['lower']['envelope']['0'][0].__setitem__(0,10**10),'strict lower gap')
test('duplicate purchase',lambda d:d['menus']['7'].__setitem__(0,d['menus']['7'][1]),'menu length')
test('lost rectangle',lambda d:d['menus']['1'].__setitem__(0,0),'static survival')
test('bad score',lambda d:d['upper'][0]['terms'][0].__setitem__(3,1000000),matrix)
test('static-only triple',lambda d:d['menus'].__setitem__('1',[63,455,504]),'insufficient survivors')

