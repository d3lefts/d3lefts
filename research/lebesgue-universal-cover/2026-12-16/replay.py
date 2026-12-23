#!/usr/bin/env python3
"""Replay the parameter-only refinement and its strict area bound."""
import contextlib
from fractions import Fraction as F
from hashlib import sha256
from io import StringIO
from pathlib import Path

from patch_verify import gu_source,kaw_source

ROOT=Path(__file__).resolve().parent
PARAMS=tuple(map(F,('190339/1500000','516/15625','16053/125000','27113/500000')))
TARGET=F('0.844085539018')

def pinned(path,want):
    data=(ROOT/'dependencies'/path).read_bytes()
    if sha256(data).hexdigest()!=want:
        raise ValueError(f'unexpected source hash for {path}')
    return data.decode()

def main():
    if not __debug__:
        raise RuntimeError('Run without -O to keep all certificate checks active.')
    gu=pinned('gu/verify.py','c73b6c1291d2f710ad81028112422d20eba9afa848f449ae63b77003dc36bd84')
    pinned('gu/PROOF.md','c015ffcd32ad5a9f87cb185afed95e2c0ad8a2817298b6a79b05330145acb4fd')
    kaw=pinned('kawane/replay_c13b_lebesgue.py','80db52f4b3c7c22975f4bab59ac7cfd79f83960decc90ae40d4456ea0bde0ff0')
    print('New parameters:',', '.join(map(str,PARAMS)))
    print('Gu replay (decimal interval arithmetic):')
    exec(compile(gu_source(gu,PARAMS,TARGET),'Gu_retarget','exec'),{'__name__':'__main__'})
    kw={'__name__':'kawane_retarget'}
    exec(compile(kaw_source(kaw),'Kawane_retarget','exec'),kw)
    results=[]
    for label,scale in [('decimal_1e60',10**60),('dyadic_2e200',1<<200)]:
        ctx=kw['IvCtx'](label,scale)
        r=kw['verify_proof'](ctx,*PARAMS,area_upper_target=TARGET,check_display_ranges=False)
        print('Kawane replay:', r)
        results.append((F(r['area_20d_lo']),F(r['area_20d_hi'])))
    assert max(lo for lo,hi in results)<=min(hi for lo,hi in results)
    # Verify both a too-small bound and a genuinely failing chord.
    for label,par,tar in [
        ('area too low',PARAMS,F('0.8440855390178')),
        ('chord cut too far',(PARAMS[0],PARAMS[1]+F(1,10000),*PARAMS[2:]),TARGET)
    ]:
        try:
            kw['verify_proof'](ctx,*par,area_upper_target=tar,check_display_ranges=False)
        except ValueError as e:
            assert ('Area upper bound' if label=='area too low' else 'Chord lemma m0') in str(e)
            print(label, ': rejected:',e)
        else:
            raise ValueError('Kawane replay accepted a negative control')
        try:
            with contextlib.redirect_stdout(StringIO()):
                exec(compile(gu_source(gu,par,tar),'Gu_retarget','exec'),{'__name__':'__main__'})
        except ArithmeticError:
            print('Gu replay also rejected:',label)
        else:
            raise ValueError('Gu replay accepted a negative control')
    print('PASS: C_13b < 0.844085539018.' )

if __name__=='__main__':
    main()
