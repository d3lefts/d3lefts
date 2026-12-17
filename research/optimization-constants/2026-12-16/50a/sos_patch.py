"""Generate rigorous degree-two triangle-aware QMC verifier overlay from pinned source."""
import hashlib
from pathlib import Path
import sys
p=Path(sys.argv[1]); src=p.read_bytes()
assert hashlib.sha256(src).hexdigest()=="65fb0ba0daba403e82b325e014fda53c52632b78d0cc4f1815228a681e109594"
s=src.decode()
needle="    # Region I: x in [1/3, 1]"
assert s.count(needle)==1
s=s.replace(needle,'''    # Triangle correction, exact outward bounds.
    if exp_neg_bounds(2 * lamf)[0] < Fraction(5, 6):
        return False, "angle too large for S<=1/5"
    def triangle_zz_yy(x_l, zz_weight, yy_weight, pl):
        a = zz_weight
        if a <= 0:
            return min(Fraction(0), yy_weight)
        if yy_weight >= 0:
            return pl * a
        # Positive-weight common neighbors obey the triangle SOS:
        # z_ik+z_jk <= (1-3*x)/2.  At x>=1/3 none can be common.
        cap = (1 - 3*x_l)/2
        if cap <= 0:
            return pl * a
        sl, _ = exp_neg_bounds(lamf * cap)
        u = min(Fraction(1, 5), 1/sl - 1)
        d = (-yy_weight) * Fraction(150,149)
        # Globally minimize the convex quadratic on [u,1/5], and
        # the linear part on [0,u]. The two agree at u.
        center = min(Fraction(1,5), max(u, u/2 + d/a))
        coeff = a + a/2 * center*(center-u) - d*center
        loss = -yy_weight
        if a >= loss:
            amgm, _ = sqrt_bounds((a*a-loss*loss)*(1-u/5))
            coeff = max(coeff, amgm)
        return pl*coeff if coeff >= 0 else coeff

'''+needle)
needle="        yy_lb = Fraction(0) if nyy_lb >= 0 else (Fraction(1) - e2u_lb) * nyy_lb"
assert s.count(needle)==1
s=s.replace(needle,needle+'''
        zz_lb = max(zz_lb + yy_lb, triangle_zz_yy(x_l, f0_iv[0], nyy_lb, e2u_lb))
        yy_lb = Fraction(0)''')
needle="        yy_lb = Fraction(0) if nyy_lb >= 0 else (Fraction(1) - e2l_lb) * nyy_lb"
assert s.count(needle)==1
s=s.replace(needle,needle+'''
        zz_lb = max(zz_lb + yy_lb, triangle_zz_yy(x_l, f0_iv[0], nyy_lb, e2l_lb))
        yy_lb = Fraction(0)''')
s=s.replace('Fraction(1, 10**6)','Fraction(1, 10**9)').replace('return False, "interval failed below minimum width"','return False, ("interval failed below minimum width",lo,hi)').replace('return False, "exceeded max_leaves"','return False, ("exceeded max_leaves",lo,hi)')
s=s.split("if __name__ == ",1)[0]
print(s)
