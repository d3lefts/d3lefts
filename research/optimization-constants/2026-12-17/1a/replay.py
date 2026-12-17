"""Exact replay of the NIGHTFALL 1a upper-bound retake (17 Dec 2026).

Run:  python3 replay.py [path/to/witness_c1a_N8388608.i64le.gz] [--out=DIR]
Without a path it downloads G. Du's pinned witness gzip (checked by SHA-256).

Steps (all integer arithmetic; every intermediate is checked by SHA-256 from RESULTS.json):
  0. Du's pinned N = 8,388,608 witness + our earlier zero-sum patch (patch.json), blocks of 32 summed.
  1-4. Our four rounded affine splits from [NW2026-1a]            (inherited, gives N = 4,194,304).
  5-6. Two rounded affine splits with N. Tiruviluamala's #981 parameters (inherited, gives N = 16,777,216).
  7. New: one rounded cubic split (polysplit.py)                   (N = 33,554,432).
  8+. New: hat-basis polish rounds (applypol.py, polish_*.json).
The final witness is scored over all 2N-1 knots by two exact programs: GMP big-integer squaring
(score_cs.c) and a four-prime NTT with CRT (ntt_parallel.c). Both must agree on N, S, M and the peak
lag, and the bound 2 N M / S^2 must equal the recorded fraction.
"""
import array, gzip, hashlib, json, re, subprocess, sys, tempfile, urllib.request
from fractions import Fraction as F
from pathlib import Path

P = Path(__file__).resolve().parent
R = json.loads((P / 'RESULTS.json').read_text())
U = ('https://raw.githubusercontent.com/math-optimization-problems/c1a-sidon-autocorrelation/'
     '6e48666980fb0fd65c8fb5dd04ba21a119f833e5/upper-bound-exact/certificate/witness_c1a_N8388608.i64le.gz')

def sha(b): return hashlib.sha256(b).hexdigest()
def need(x, msg):
    if not x: raise SystemExit('FAIL: ' + msg)
def run(argv, cwd): return subprocess.check_output([str(a) for a in argv], cwd=cwd, text=True)
def gmp_fields(t):
    m = re.fullmatch(r'N=(\d+) S=(\d+) M=(\d+) k=(\d+) ties=(\d+)\s*', t); need(m, t)
    return tuple(map(int, m.groups()))

def score(q, name):
    g = gmp_fields(run(['./gmp', name], q))
    n = json.loads(run(['./ntt', '--mode', 'c1a', '--format', 'i64le_raw', name], q))
    need(n['direct_lag_verified'], 'NTT direct recheck')
    need((n['N'], int(n['abs_sum_S']), int(n['max_abs_ck']), n['deciding_lag']) == g[:4], 'GMP/NTT disagree')
    return g

def main():
    need(sys.byteorder == 'little', 'little-endian host required')
    args = [a for a in sys.argv[1:] if not a.startswith('--')]
    outs = [a[6:] for a in sys.argv[1:] if a.startswith('--out=')]
    blob = Path(args[0]).read_bytes() if args else urllib.request.urlopen(U, timeout=120).read()
    need(sha(blob) == R['upstream_gzip_sha256'], 'wrong Du gzip')
    raw = gzip.decompress(blob); need(sha(raw) == R['upstream_raw_sha256'], 'wrong Du raw bytes')
    with tempfile.TemporaryDirectory() as t:
        q = Path(t)
        (q / 'upstream.bin').write_bytes(raw); del raw, blob
        run([sys.executable, '-I', P / 'apply.py', 'upstream.bin', P / 'patch.json', 'parent.bin'], q)
        need(sha((q / 'parent.bin').read_bytes()) == R['patched_sha256'], 'wrong patched witness')
        h = array.array('Q'); h.frombytes((q / 'parent.bin').read_bytes())
        array.array('Q', (sum(h[i:i + 32]) for i in range(0, len(h), 32))).tofile((q / 's0.bin').open('wb'))
        del h
        run(['cc', '-O3', P / 'refine_affine.c', '-o', 'split'], q)
        run(['cc', '-O3', P / 'score_cs.c', '-lgmp', '-o', 'gmp'], q)
        run(['cc', '-O3', '-fopenmp', P / 'ntt_parallel.c', '-lz', '-o', 'ntt'], q)
        cur = 's0.bin'
        for i, st in enumerate(R['stages'], 1):
            dst = f's{i}.bin'
            if st['kind'] == 'affine':
                run(['./split', cur, dst, st['a'], st['b'], st['D']], q)
            elif st['kind'] == 'poly':
                run([sys.executable, '-I', P / 'polysplit.py', cur, dst, st['D']] + st['c'], q)
            elif st['kind'] == 'polish':
                run([sys.executable, '-I', P / 'applypol.py', cur, dst, P / st['file']], q)
            need(sha((q / dst).read_bytes()) == st['sha256'], f'wrong rebuilt stage {i}')
            print(f"stage {i} ({st['kind']}, {st['origin']}) rebuilt, sha256 ok", flush=True)
            if 'check' in st:
                N, S, M, k, ties = score(q, dst)
                need([N, S, M, k, ties] == st['check'], f'stage {i} values differ from record')
                print(f'  stage {i} exact bound {F(2*N*M, S*S)} (GMP and NTT agree)', flush=True)
            cur = dst
        fin = R['final']
        N, S, M, k, ties = score(q, cur)
        need([N, S, M, k, ties] == [fin['N'], fin['S'], fin['M'], fin['peak_lag'], fin['ties']], 'final values')
        x = F(2 * N * M, S * S)
        need(x == F(fin['exact_fraction']), 'fraction')
        up = F(fin['upward_rounded_18'])
        need(0 <= up - x < F(1, 10**18), 'rounding')
        bar = F(R['compare']['tir981_exact_fraction'])
        need(x < bar, 'not below #981')
        print('FINAL N=%d S=%d M=%d peak=%d ties=%d' % (N, S, M, k, ties))
        print('C_1a <=', fin['upward_rounded_18'], '(rounded up); exact', fin['exact_fraction'])
        print('below #981 by', float(bar - x), '; GMP and NTT agree on all 2N-1 knots')
        if outs:
            o = Path(outs[0]); o.mkdir(parents=True, exist_ok=True)
            for i in (len(R['stages']) - 1, len(R['stages'])):
                (o / f's{i}.bin').write_bytes((q / f's{i}.bin').read_bytes())
            print('kept last two witnesses in', o)

if __name__ == '__main__':
    main()
