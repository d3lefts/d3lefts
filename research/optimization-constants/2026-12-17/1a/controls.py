"""Negative controls. Run after: python3 replay.py --out=DIR   then: python3 controls.py DIR
Each control must be REJECTED; the script exits non-zero if any is accepted."""
import array, json, re, subprocess, sys, tempfile, hashlib
from fractions import Fraction as F
from pathlib import Path
P = Path(__file__).resolve().parent
R = json.loads((P / 'RESULTS.json').read_text()); fin = R['final']
d = Path(sys.argv[1]).resolve(); n_st = len(R['stages'])
def run(a, c): return subprocess.check_output([str(x) for x in a], cwd=c, text=True)
def score(q, name):
    m = re.fullmatch(r'N=(\d+) S=(\d+) M=(\d+) k=(\d+) ties=(\d+)\s*', run(['./gmp', name], q))
    g = tuple(map(int, m.groups()))
    n = json.loads(run(['./ntt', '--mode', 'c1a', '--format', 'i64le_raw', name], q))
    assert n['direct_lag_verified'] and (n['N'], int(n['abs_sum_S']), int(n['max_abs_ck']), n['deciding_lag']) == g[:4]
    return g
def accepted(g):
    N, S, M, k, t = g
    return [N, S, M, k, t] == [fin['N'], fin['S'], fin['M'], fin['peak_lag'], fin['ties']] and \
        F(2 * N * M, S * S) <= F(fin['upward_rounded_18'])
bad = 0
with tempfile.TemporaryDirectory() as t:
    q = Path(t)
    run(['cc', '-O3', P / 'score_cs.c', '-lgmp', '-o', 'gmp'], q)
    run(['cc', '-O3', '-fopenmp', P / 'ntt_parallel.c', '-lz', '-o', 'ntt'], q)
    h = array.array('Q'); h.frombytes((d / f's{n_st}.bin').read_bytes())
    i = fin['peak_lag'] // 2
    for name, add in (('mass +10^12 at a peak cell', 10**12), ('one unit at a peak cell', 1)):
        g2 = array.array('Q', h); g2[i] += add; g2.tofile((q / 'c.bin').open('wb'))
        g = score(q, 'c.bin'); b = F(2 * g[0] * g[2], g[1] ** 2)
        ok = accepted(g); bad += ok
        print(f'control [{name}]: bound {float(b):.18f}, ' + ('ACCEPTED (bad)' if ok else 'rejected, values differ from the record'), flush=True)
    del h
    A = json.loads((P / R['stages'][-1]['file']).read_text()); A['A'][0] = -A['A'][0]
    (q / 'pol.json').write_text(json.dumps(A))
    run([sys.executable, '-I', P / 'applypol.py', d / f's{n_st-1}.bin', q / 'r.bin', q / 'pol.json'], q)
    s = hashlib.sha256((q / 'r.bin').read_bytes()).hexdigest()
    ok = s == R['stages'][-1]['sha256']; bad += ok
    print('control [flip one polish coefficient]: witness hash ' + ('matches (bad)' if ok else 'differs, rejected'))
    x = F(fin['exact_fraction']); lower = F(fin['upward_rounded_18']) - F(1, 10**18)
    ok = x <= lower; bad += ok
    print('control [claim one unit lower in the 18th decimal]: ' + ('ACCEPTED (bad)' if ok else 'rejected, exact value exceeds it'))
print('all controls rejected' if bad == 0 else f'{bad} control(s) accepted'); sys.exit(1 if bad else 0)
