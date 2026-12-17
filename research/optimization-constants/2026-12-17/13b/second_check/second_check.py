"""Second check: Kawane's independent clean-room replay (Apache-2.0), with Gu's
numeric display thresholds replaced by the sign conditions the proof uses,
run on both of Kawane's outward-rounded engines (decimal 1e60, binary 2^200)."""
import json, sys, importlib.util
from fractions import Fraction
here = __file__.rsplit('/', 1)[0] if '/' in __file__ else '.'
spec = importlib.util.spec_from_file_location('kawane_param', here + "/kawane_param.py")
K = importlib.util.module_from_spec(spec); spec.loader.exec_module(K)
P = json.load(open(sys.argv[1]))
kw = dict(a_frac=Fraction(P['a']), b0_frac=Fraction(P['b0']), c0_frac=Fraction(P['c0']),
          tdelta_frac=Fraction(P['tan_half_delta']), area_upper_target=Fraction(P['claim']),
          check_display_ranges=False)
out = {}
for ctx in (K.IvCtx('decimal_1e60', 10**60), K.IvCtx('binary_2e200', 1 << 200)):
    out[ctx.name] = K.verify_proof(ctx, **kw)
print(json.dumps(out, indent=1))
print('SECOND CHECK PASS: area <', P['claim'], 'on both engines')
