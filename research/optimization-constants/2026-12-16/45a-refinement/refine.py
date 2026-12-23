#!/usr/bin/env python3
"""Generate the local 45a replay from the pinned upstream verifier."""
from pathlib import Path
import hashlib
import sys

src = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(src).hexdigest() == "96f3556f1fba1716aea913afe5a620ce2c25ac82445c87143fce2ccb92d268be"
code = src.decode()
def once(old, new):
    global code
    assert code.count(old) == 1, old
    code = code.replace(old, new)
if len(sys.argv) > 2 and sys.argv[2] == "fine":
    once("G = 32768\n", "G = 131072\n")
once('    bx12 = Counter()\n','    bx12 = Counter()\n    joint = Counter()\n')
once('            bx12[s12] += wv\n', '''            bx12[s12] += wv
            parts = tuple(sorted(tuple(sorted(pv[j % 3] * qv[j] for j in range(c,12,3))) for c in range(3)))
            joint[parts] += wv
''')
once('    return bx3, bx12, m_bx, a_law, m_a','    assert sum(joint.values()) == m_bx\n    return bx3, bx12, joint, m_bx, a_law, m_a')
once('    bx3, bx12, m_bx, a_law, m_a = build_base_laws()', '    bx3, bx12, joint, m_bx, a_law, m_a = build_base_laws()')
once('        "bx12": bx12,','        "bx12": bx12,\n        "joint": joint,')
once('    total_corr = corr_331 + corr_673', '''    both = 0
    def alternate(u, T, masses, chunks):
        # Direct sum of capped integer survivor masses, scaled by 180.
        # Unlike tent_lb_int, this keeps one denominator until the end.
        cap = 180 * S_HALF
        coarse = min(154 * T * u, cap)
        fine = 0
        for j in range(3):
            for d in range(3):
                for h in chunks[d]:
                    left = (T - h) - F(masses[j] - (h if d == j else 0), 5)
                    fine += min(int(left * 180) * u, cap)
        num = 36 * coarse - fine
        assert num >= 0
        return num // (36*180)
    checked = 0
    for chunks, count in ctx["joint"].items():
        masses = tuple(map(sum, chunks))
        T = sum(masses)
        if T == 0:
            continue
        w = count * S // m_bx
        if not w:
            continue
        # Coefficients scaled by 180: remove the mod-48 class k
        # and one fifth of the still-surviving mod-12 class c.
        B = tuple(36 * (5 * (T - s) - masses[c] + (s if c == d else 0))
                  for c in range(3) for d in range(3) for s in chunks[d])
        assert min(B) >= 0 and sum(B) == 36 * 154 * T
        acc = 0
        Bmin, Bmax = min(B), max(B)
        for u0, u1, p in u_entries:
            # Outside the interval where different phases saturate,
            # the Jensen gap is zero. These skips are exact.
            if u0 * Bmax <= 180 * S_HALF or u1 * Bmin >= 180 * S_HALF:
                continue
            gap = tent_lb_int(u0, u1, T, B, 36, 154, 180)
            if gap:
                if checked < 4096:
                    assert gap <= min(alternate(u0,T,masses,chunks), alternate(u1,T,masses,chunks))
                    checked += 1
                acc += p * gap // S
        both += w * acc // S
    assert checked == 4096, checked
    corr_both = p_e * F(15,331) * F(12,673) * F(both,S)
    total_corr = corr_331 + corr_673 + corr_both''')
once('        "total_corr": total_corr,','        "total_corr": total_corr,\n        "corr_both": corr_both,')
code = code.split('\ndef main():', 1)[0]
code += '''
ctx = load_context(pathlib.Path(__file__).resolve().parent / "data")
r = evaluate_bound(ctx, F(489253455114,10**12) if G > 32768 else F(489255591,10**9))
if G == 131072:
    assert r["new_ub"] == F(2513082204300523953367319,5136565062614701058293760)
for key in ("old_ub", "corr_331", "corr_673", "corr_both", "new_ub", "u_bins", "width_pad"):
    print(key, r[key], fmt_dec(r[key],20))
assert r["corr_both"] > 0
'''
print(code)
