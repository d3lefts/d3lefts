#!/usr/bin/env python3
"""Run every finite certificate for "Branch to Find, Magic to Hide" (v2).

    python3 verify_all.py            # all standard-library checks
    python3 verify_all.py --sweep    # also replay the Section 15 sweep (needs numpy, sympy)
    python3 verify_all.py --logs logs  # also write one log file per check

Each check is an ordinary script in checks/ and can be run on its own.
"""
import argparse
import os
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
CHECKS = [
    ('seed_check.py', 'Theorems 13.1 and 13.3'),
    ('sync_check.py', 'Theorem 14.2 and Corollary 14.3 (E_2), Lemma 14.1'),
    ('t_count_check.py', 'Theorem 13.4'),
    ('check_table2_rows.py', 'Table 2 finite rows'),
    ('check_small_codes.py', 'Table 2 (independent), Proposition 16.3 for m = 3, 4, 5'),
    ('check_distinction_strict_gaps.py', 'Theorem 12.1, Theorem 12.3 at t = 1'),
    ('check_topology_frontier.py', 'Example 7.3'),
    ('check_observation_transport.py', 'Lemma 18.1, Table 5'),
]
SWEEP = ('check_code_sweep.py', 'Section 15 sweep, Table 4')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--sweep', action='store_true')
    ap.add_argument('--logs', metavar='DIR')
    opts = ap.parse_args()
    todo = CHECKS + ([SWEEP] if opts.sweep else [])
    if opts.logs:
        os.makedirs(opts.logs, exist_ok=True)
    failed = []
    start = time.monotonic()
    for name, scope in todo:
        t0 = time.monotonic()
        proc = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'checks', name)],
                              capture_output=True, text=True, cwd=HERE)
        dt = time.monotonic() - t0
        status = 'PASS' if proc.returncode == 0 else 'FAIL'
        print('=== %s (%s): %s in %.1f s' % (name, scope, status, dt))
        print(proc.stdout.rstrip())
        if proc.returncode:
            print(proc.stderr.rstrip())
            failed.append(name)
        if opts.logs:
            with open(os.path.join(opts.logs, name.replace('.py', '.log')), 'w') as fh:
                fh.write('# %s -- %s\n# python %s\n# exit status %d, %.1f s\n'
                         % (name, scope, sys.version.split()[0], proc.returncode, dt))
                fh.write(proc.stdout)
                if proc.returncode:
                    fh.write(proc.stderr)
    print('\n%d of %d checks passed in %.1f s.' % (len(todo) - len(failed), len(todo), time.monotonic() - start))
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
