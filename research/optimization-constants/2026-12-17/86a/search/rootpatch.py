import numpy as np, mpmath as mp, solver_core as sc
_cache={}
def _roots(q):
    k=tuple(int(c) for c in q)
    if k not in _cache:
        mp.mp.dps=80
        r=mp.polyroots([mp.mpf(c) for c in k[::-1]],maxsteps=400,extraprec=400)
        _cache[k]=(np.log(abs(float(k[-1]))),np.array([complex(z) for z in r]))
    return _cache[k]
def eval_log_abs_poly(x_pts,coeffs):
    ll,r=_roots(coeffs); x=np.asarray(x_pts,dtype=np.float64)
    out=np.full(x.shape,ll)
    for z in r:
        with np.errstate(divide='ignore'): out+=np.log(np.abs(x-z))
    return out
sc.eval_log_abs_poly=eval_log_abs_poly
