"""Negative controls: every tampered certificate below must be refused.
Usage: python3 -I -B negative_controls.py  (run from the bundle root)."""
import json, os, subprocess, sys, tempfile
ROOT = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(ROOT, 'verify.py')).read()
gu = open(os.path.join(ROOT, 'upstream', 'gu', 'verify.py')).read()
P = json.load(open(os.path.join(ROOT, 'params.json')))

def run_source(text):
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, 'verify.py'); open(f, 'w').write(text)
        return subprocess.run([sys.executable, '-I', '-B', f], capture_output=True, text=True)

def run_second(params):
    with tempfile.TemporaryDirectory() as d:
        f = os.path.join(d, 'p.json'); json.dump(params, open(f, 'w'))
        return subprocess.run([sys.executable, '-I', '-B', os.path.join(ROOT, 'second_check', 'second_check.py'), f],
                              capture_output=True, text=True)

def tamper(old, new, text=src):
    assert text.count(old) == 1, old
    return text.replace(old, new)

def why(r):
    lines = (r.stderr or r.stdout).strip().splitlines()
    return lines[-1] if lines else ''

cases = [
 ('NC1 area claim tightened to 0.844083153299406 (below the certified enclosure)',
  run_source(tamper('"0.84408315329940602", "0.844083153299407")', '"0.84408315329940602", "0.844083153299406")'))),
 ('NC2 c0 raised by 1e-6', run_source(tamper('iv("1267253818731593/10000000000000000")', 'iv("1267263818731593/10000000000000000")'))),
 ('NC3 tan(delta/2) raised by 1e-5', run_source(tamper('iv("67238848628481/1000000000000000")', 'iv("67248848628481/1000000000000000")'))),
 ('NC4 b0 lowered by 1e-6', run_source(tamper('iv("338598786618164/10000000000000000")', 'iv("338588786618164/10000000000000000")'))),
 ("NC5 Gu's unchanged parameters with the new area claim",
  run_source(tamper('between(area, "0.84408618768656608", "0.84408618768656634")',
                    'between(area, "0.84408618768656608", "0.844083153299407")', gu))),
]
for name, key, delta in [('NC6 second check: c0 raised by 1e-6', 'c0', '1/1000000'),
                         ('NC7 second check: tan(delta/2) raised by 1e-5', 'tan_half_delta', '1/100000'),
                         ('NC8 second check: b0 lowered by 1e-6', 'b0', '-1/1000000')]:
    from fractions import Fraction
    q = dict(P); q[key] = str(Fraction(q[key]) + Fraction(delta)); cases.append((name, run_second(q)))
q = dict(P); q['claim'] = '0.844083153299406'; cases.append(('NC9 second check: claim 0.844083153299406', run_second(q)))
q = {'a': '126252479/1000000000', 'b0': '33859859/1000000000', 'c0': '126725321/1000000000', 'tan_half_delta': '16809843/250000000', 'claim': '0.844083153299407'}
cases.append(('NC10 second check: previous record parameters (NW2026-13bB) with the new claim', run_second(q)))

ok = True
for name, r in cases:
    refused = r.returncode != 0
    ok &= refused
    print(('REFUSED  ' if refused else 'ACCEPTED ') + name + ' :: ' + why(r))
print('ALL NEGATIVE CONTROLS REFUSED' if ok else 'A NEGATIVE CONTROL WAS ACCEPTED')
sys.exit(0 if ok else 1)
