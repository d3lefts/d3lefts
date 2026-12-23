"""Run verify_param.py's checks in 'collect margins' mode for given parameters.
Returns (area_mid, margins list) or None if a structural requirement fails."""
import sys, io, contextlib
from fractions import Fraction
SRC = open(__file__.replace('explore.py','verify_param.py')).read()
SRC = SRC.replace('_P = _json.load(open(_os.environ.get("PARAMS13B", "params.json")))', '_P = __PARAMS__')

def evaluate(params, scale_digits=40, skip_curve=False):
    src = SRC.replace('SCALE = 10**55', f'SCALE = 10**{scale_digits}')
    ns = {'__name__': 'explore', '__PARAMS__': params}
    margins = []
    try:
        exec(compile(src, 'verify_param', 'exec'), ns)
        I = ns['I']; iv = ns['iv']; S = ns['SCALE']
        def pos(*xs):
            for x in xs:
                margins.append(iv(x).lo / S)
        def between(x, lo, hi):
            pos(x - iv(lo), iv(hi) - x)
        ns['pos'] = pos; ns['between'] = between
        with contextlib.redirect_stdout(io.StringIO()):
            for fn in ('verify_dual','verify_boundary','verify_sprague','verify_lower_chord','verify_top','verify_symmetries'):
                ns[fn]()
            area = ns['verify_area']()
        return (area.lo + area.hi) / 2 / S, margins
    except (ArithmeticError, ZeroDivisionError, ValueError) as e:
        return None

if __name__ == '__main__':
    import json
    p = json.load(open(sys.argv[1]))
    r = evaluate(p)
    print(r[0], min(r[1]), sorted(r[1])[:5])
