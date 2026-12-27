"""Deliberately damage copies of the rational certificate and require rejection."""
import tempfile, pathlib, subprocess, json, sys
base=pathlib.Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as d:
    f=pathlib.Path(d)/'variant.json'
    for test in ['bad_upper_norm','readable_lower_term','indefinite_envelope','missing_upper_case']:
        v=json.loads((base/'cert.json').read_text())
        if test=='bad_upper_norm':v['upper'][0]['terms'][0][-1]+=10000
        if test=='readable_lower_term':v['lower']['terms'][0][0]=0
        if test=='indefinite_envelope':v['lower']['envelope']['0'][0][0]=-500000
        if test=='missing_upper_case':del v['upper'][-1]
        f.write_text(json.dumps(v))
        r=subprocess.run([sys.executable,str(base/'verify.py'),str(f)],capture_output=True,text=True)
        if r.returncode==0 or 'ValueError: failed check' not in r.stderr:
            raise RuntimeError('control did not fail as expected',test,r.stderr)
        print('PASS rejected',test)
