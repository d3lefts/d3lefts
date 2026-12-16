from pathlib import Path
import re
from fractions import Fraction as F

def gu_source(text, params, target):
    a,b,c,t=params
    def change(old,new):
        nonlocal text
        assert text.count(old)==1, (old,text.count(old))
        text=text.replace(old,new)
    change('iv("19/150"), iv("13/400"), iv("1287/10000")',
           ', '.join(f'iv("{x}")' for x in (a,b,c)))
    change('half_angle(iv("27/500"))',f'half_angle(iv("{t}"))')
    # The proof uses signs, not the original numerical reporting bands.
    # The one nonzero level used for exclusion is 1/2.
    change('    between(d[0].value(), "-0.027", "-0.012")\n'
           '    between(d[1].value(), "-0.015", "-0.005")',
           '    pos(-d[0].value(), -d[1].value())')
    change('pos(cross-iv("0.00000049"), dot(yn, j).value()-iv("0.35"),\n        dot(yl, k).value()-iv("0.03"))',
           'pos(cross, dot(yn, j).value(), dot(yl, k).value())')
    change('    between(D(a), "0.14112", "0.14113")\n    between(d0, "0.13916", "0.13917")\n','')
    change('    between(Bfun(T), "0.0919", "0.0920")\n','')
    change('dot(t, Aminus)-iv("0.515")','dot(t, Aminus)-half')
    for value in ['0.00024','0.128','0.013','0.0002','0.018']:
        change(f'-iv("{value}")','')
    change('    between(lam, "0.6653", "0.6654")\n    between(mu, "0.3834", "0.3835")\n'
           '    pos(dx-iv("0.0001349"), dy-iv("0.0002300"), bound-iv("0.00001871"))\n'
           '    between(rx, "0.345575332618", "0.345575332619")\n'
           '    between(ry, "1.992247515312", "1.992247515313")',
           '    pos(dx, dy, bound, rx, ry)')
    change('    between(polygon, "0.84376095360124491", "0.84376095360124492")\n'
           '    between(circles, "0.00031694164364815", "0.00031694164364816")\n'
           '    between(curved, "0.00000829244167301", "0.00000829244167327")\n'
           '    between(area, "0.84408618768656608", "0.84408618768656634")',
           f'    pos(iv("{target}")-area)')
    change('    verify_dual()\n    verify_boundary()',
           '    pos(-p[1], p[0]-r)  # 0 < sigma < pi/6\n'
           '    verify_dual()\n    verify_boundary()')
    return text

def kaw_source(text):
    pairs={
        'm0.gt_frac(1871, 10**8)':'m0.gt_frac(0, 1)',
        'm1.gt_frac(1349, 10**7)':'m1.gt_frac(0, 1)',
        'm2.gt_frac(2300, 10**7)':'m2.gt_frac(0, 1)',
        'gx_R.gt_frac(345575332618, 10**12)':'gx_R.gt_frac(0, 1)',
        'gy_U.gt_frac(1992247515312, 10**12)':'gy_U.gt_frac(0, 1)',
        'beta_T.gt_frac(919, 10**4) and beta_T.lt_frac(920, 10**4)':'beta_T.gt(b0) and beta_T.lt(a)',
        'gp1_rng.gt_frac(-27, 1000) and gp1_rng.lt_frac(-12, 1000)':'gp1_rng.lt_frac(0, 1)',
        'gp2_rng.gt_frac(-15, 1000) and gp2_rng.lt_frac(-5, 1000)':'gp2_rng.lt_frac(0, 1)',
        'curv_rng.gt_frac(49, 10**8)':'curv_rng.gt_frac(0, 1)',
        'branch_j_rng.gt_frac(35, 100)':'branch_j_rng.gt_frac(0, 1)',
        'branch_k_rng.gt_frac(3, 100)':'branch_k_rng.gt_frac(0, 1)',
        '.gt_frac(13, 1000)':'.gt_frac(0, 1)',
        '.gt_frac(18, 1000)':'.gt_frac(0, 1)',
        '.gt_frac(2, 10000)':'.gt_frac(0, 1)',
        '.gt_frac(515, 1000)':'.gt_frac(1, 2)',
        '.gt_frac(24, 10**5)':'.gt_frac(0, 1)',
        '.gt_frac(128, 1000)':'.gt_frac(0, 1)',
        '    cos_d, sin_d = rot_from_tan_half(tdelta_frac)':
         '    assert 0 < tdelta_frac < Fraction(1,4) and a_frac > 0 and b0_frac > 0\n'
         '    cos_d, sin_d = rot_from_tan_half(tdelta_frac)\n    assert cos_d.gt(r)',
    }
    for old,new in pairs.items():
        assert text.count(old)==1,(old,text.count(old))
        text=text.replace(old,new)
    return text
