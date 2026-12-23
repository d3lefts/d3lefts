"""Checks the planar convex cover defined in PROOF.md. Python standard library only.

All interval endpoints are integers in units of 10**(-55). The curve parameter
always ranges over the whole of [-1,1]; polynomials with a remainder term carry
the coordinates together with their first and second derivatives.
"""

from fractions import Fraction
from math import comb, isqrt


SCALE = 10**55
ORDER = 24


def require(p):
    if not p:
        raise ArithmeticError("required inequality not verified")


def ceildiv(a, b):
    return -((-a) // b)


def fixed(a, places=20):
    b = 10**places
    return ("-" if a < 0 else "") + f"{abs(a)//b}.{abs(a)%b:0{places}d}"


class I:
    """Closed interval; lo and hi are scaled by SCALE."""

    def __init__(self, lo, hi):
        require(type(lo) is int and type(hi) is int and lo <= hi)
        self.lo, self.hi = lo, hi

    def __repr__(self):
        m = SCALE // 10**20
        return f"[{fixed(self.lo//m)}, {fixed(ceildiv(self.hi,m))}]"

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, y):
        if not isinstance(y, (int, I)):
            return NotImplemented
        y = iv(y)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if not isinstance(y, (int, I)):
            return NotImplemented
        y = iv(y)
        p = (self.lo*y.lo, self.lo*y.hi, self.hi*y.lo, self.hi*y.hi)
        return I(min(p)//SCALE, ceildiv(max(p), SCALE))

    __rmul__ = __mul__

    def __truediv__(self, y):
        if not isinstance(y, (int, I)):
            return NotImplemented
        y = iv(y)
        require(y.lo > 0)
        return self * I(SCALE**2//y.hi, ceildiv(SCALE**2, y.lo))

    def __rtruediv__(self, y):
        return iv(y)/self

    def sqrt(self):
        require(self.lo >= 0)
        return I(isqrt(self.lo*SCALE), isqrt(self.hi*SCALE) + 1)


def iv(a):
    if isinstance(a, I):
        return a
    require(isinstance(a, (int, str)))
    q = Fraction(a) * SCALE
    return I(q.numerator//q.denominator, ceildiv(q.numerator, q.denominator))


def pos(*xs):
    for x in xs:
        if iv(x).lo <= 0:
            raise ArithmeticError(f"positivity not established: {x}")


def between(x, a, b):
    pos(x-iv(a), iv(b)-x)


zero, one = iv(0), iv(1)
half = one/2
unit, nonnegative = I(-SCALE, SCALE), I(0, SCALE)


class Taylor:
    """f(s)=a[0]+...+a[n-1]s^(n-1)+r(s)s^n, with r(s) in a[n]."""

    def __init__(self, a):
        require(len(a) == ORDER+1 and all(isinstance(b, I) for b in a))
        self.a = a

    def __neg__(self):
        return Taylor([-x for x in self.a])

    def __add__(self, y):
        if not isinstance(y, (int, I, Taylor)):
            return NotImplemented
        return Taylor([a+b for a, b in zip(self.a, series(y).a)])

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return (-self) + y

    def __mul__(self, y):
        if isinstance(y, (int, I)):
            return Taylor([x*y for x in self.a])
        if not isinstance(y, Taylor):
            return NotImplemented
        c = [zero]*(ORDER+1)
        for i, a in enumerate(self.a):
            for j, b in enumerate(y.a):
                k = i+j
                if k <= ORDER:
                    c[k] += a*b
                else:
                    c[ORDER] += a*b*(unit if (k-ORDER)%2 else nonnegative)
        return Taylor(c)

    __rmul__ = __mul__

    def value(self):
        # Even and odd parts, each by Horner's scheme in s² ∈ [0,1].
        def horner(cs):
            v = zero
            for x in reversed(cs):
                v = x + v*nonnegative
            return v
        return horner(self.a[::2]) + unit*horner(self.a[1::2])

    def __truediv__(self, y):
        if not isinstance(y, (int, I, Taylor)):
            return NotImplemented
        y = series(y)
        q = [zero]*(ORDER+1)
        for i in range(ORDER):
            q[i] = (self.a[i] - sum(y.a[i-j]*q[j] for j in range(i)))/y.a[0]
        p = Taylor(q)
        rem = (self - p*y).a[ORDER]/y.value()
        return Taylor(q[:-1]+[rem])

    def __rtruediv__(self, y):
        return series(y)/self

    def sqrt(self):
        q = [zero]*(ORDER+1)
        q[0] = self.a[0].sqrt()
        for i in range(1, ORDER):
            q[i] = (self.a[i] - sum(q[i-j]*q[j] for j in range(1, i)))/(2*q[0])
        p = Taylor(q)
        rem = (self - p*p).a[ORDER]/(self.value().sqrt()+p.value())
        return Taylor(q[:-1]+[rem])

    def mean(self):
        # (1/2) ∫_{-1}^1 f(s) ds. The last interval is integrated against a nonnegative weight.
        require(ORDER%2 == 0)
        return sum(self.a[k]/(k+1) for k in range(0, ORDER+1, 2))


def series(x):
    return x if isinstance(x, Taylor) else Taylor([iv(x)]+[zero]*ORDER)


class Jet:
    """A function with its first and second derivatives."""

    def __init__(self, x, d=0, e=0):
        self.x, self.d, self.e = series(x), series(d), series(e)

    def __neg__(self):
        return Jet(-self.x, -self.d, -self.e)

    def __add__(self, v):
        v = jet(v)
        return Jet(self.x+v.x, self.d+v.d, self.e+v.e)

    __radd__ = __add__

    def __sub__(self, v):
        return self+(-v)

    def __rsub__(self, v):
        return (-self)+v

    def __mul__(self, v):
        if not isinstance(v, Jet):
            return Jet(self.x*v, self.d*v, self.e*v)
        return Jet(self.x*v.x, self.x*v.d+self.d*v.x,
                   self.x*v.e+2*self.d*v.d+self.e*v.x)

    __rmul__ = __mul__

    def __truediv__(self, v):
        v = jet(v)
        a = self.x/v.x
        b = (self.d-a*v.d)/v.x
        return Jet(a, b, (self.e-2*b*v.d-a*v.e)/v.x)

    def __rtruediv__(self, v):
        return jet(v)/self

    def sqrt(self):
        a = self.x.sqrt()
        b = self.d/(2*a)
        return Jet(a, b, (self.e-2*b*b)/(2*a))


def jet(x):
    return x if isinstance(x, Jet) else Jet(x)


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def mul(t, a):
    return t*a[0], t*a[1]


def J(a):
    return -a[1], a[0]


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def det(a, b):
    return dot(J(a), b)


def sq(x):
    return x*x


r = iv(3).sqrt()/2
u, v, w = (one, zero), (half, r), (-half, r)
j, k = J(v), mul(-1, J(w))


def rot(a, b):
    return a[0]*b[0]-a[1]*b[1], a[1]*b[0]+a[0]*b[1]


def S(x):
    return sub(mul(2*dot(x, v), v), x)


def M(d):
    return -half, d


def N(b):
    return add(mul(-half, v), mul(b, j))


def L(c):
    return add(mul(-half, w), mul(c, k))


def D(c):
    l = L(c)
    return l[1]+(1-sq(l[0]+half)).sqrt()


def Bfun(x):
    return dot(j, x)-(1-sq(dot(v, x)+half)).sqrt()


def Cfun(x):
    return dot(k, x)-(1-sq(dot(w, x)+half)).sqrt()


def meet(m, l):
    h = sub(l, m)
    return add(mul(half, add(m, l)), mul((1/dot(h, h)-half*half).sqrt(), J(h)))


def X(b, c):
    return meet(N(b), L(c))


a, b0, c0 = iv("1262525626187626/10000000000000000"), iv("338598786618164/10000000000000000"), iv("1267253818731593/10000000000000000")
d0 = D(c0)
R, U = X(b0, c0), X(-b0, d0)
Q, G, I0 = L(a), L(D(a)), X(a, a)
h = sub(R, Q)
h2 = dot(h, h)
T = add(Q, mul(1/h2, sub(h, mul((h2-1).sqrt(), J(h)))))


def reflected_curve(s):
    x = add(R, mul((s+1)*half, sub(T, R)))
    return X(-Bfun(x), D(Cfun(x)))


def components(pt, name):
    return tuple(getattr(i, name) for i in pt)


def verify_curve():
    s = Jet(Taylor([zero, one]+[zero]*(ORDER-1)), 1)
    y = reflected_curve(s)
    z, d, e = (components(y, name) for name in ("x", "d", "e"))
    cross = det(d, e).value()
    x = add(R, mul((s.x+1)*half, sub(T, R)))
    yn = sub(z, N(-Bfun(x)))
    yl = sub(z, L(D(Cfun(x))))
    print("curve derivatives", d[0].value(), d[1].value(), "curvature numerator", cross)
    print("curve branches", dot(yn, j).value(), dot(yl, k).value())
    between(d[0].value(), "-0.0093", "-0.0067")
    between(d[1].value(), "-0.0047", "-0.0032")
    pos(cross-iv("0.00000061"), dot(yn, j).value()-iv("0.35"),
        dot(yl, k).value()-iv("0.03"))
    return det(z, d).mean()


def half_angle(m):
    return (1-m*m)/(1+m*m), 2*m/(1+m*m)


p = half_angle(-2*a)
q = rot(v, p)
f, e0 = (-r, half), (-r, -half)
Eminus = (-p[0], p[1])
Aminus = S(q)
B, F, D0 = (half, r/3), (-half, r/3), (zero, -2*r/3)
Z, Zb = (half, -a), add(N(-a), v)
H = sub(Z, u)
R0 = mul(half/dot(mul(-1, p), f), f)
s0 = (1-sq(half-R0[0])).sqrt()-R0[1]
Zs = (half, -s0)
proj = half-dot(e0, Z)
Ue = add(Z, sub(mul(proj, e0), mul((1-proj*proj).sqrt(), J(e0))))
Te = meet(Zs, Zb)
Ie, Ic = sub(Zb, q), add(M(a), p)
Pr, Pl = add(N(a), v), add(G, w)
V = reflected_curve(one)


def rightturn_normal(x, y):
    return mul(-1, J(sub(y, x)))


def ordered(*vectors):
    # The first and last vectors are hexagon normals 60 degrees apart.
    # Membership in the sector is checked explicitly.
    for n in vectors[1:-1]:
        pos(det(vectors[0], n), det(n, vectors[-1]))
    for x, y in zip(vectors, vectors[1:]):
        pos(det(x, y), dot(x, y))


def verify_boundary():
    # Support normals at the six corners, in counterclockwise order.
    ordered(mul(-1, u), sub(Ue, Z), rightturn_normal(Ue, Te),
            sub(Te, Zb), mul(-1, q), mul(-1, v))
    ordered(mul(-1, v), mul(-1, w))
    ordered(mul(-1, w), sub(G, M(a)), p, u)
    ordered(u, v)
    d = components(reflected_curve(Jet(-1, 1)), "d")
    d = tuple(t.value() for t in d)
    g0 = mul(-1, J(d))
    ordered(v, sub(I0, N(a)), sub(I0, Q), sub(T, Q),
            rightturn_normal(R, U), g0, sub(V, G), w)
    ordered(w, mul(-1, u))
    pos(h2-1, dot(sub(R, T), J(sub(T, Q))))
    # Straight pieces: direction, with the origin on the inner side.
    edges = [(F, H), (Ue, Te), (Ie, N(a)), (N(a), D0), (D0, G),
             (Ic, Z), (Z, B), (B, Pr), (T, R), (R, U), (Pl, F)]
    for x, y in edges:
        pos(det(x, y))
    print("points R, U, T, V", R, U, T, V)


def verify_sprague():
    # On a short arc, every unit normal lies in the positive cone of the two end normals.
    # In each line the projection at the other end is exactly 0, by
    # H-Z=-u, Ie-Zb=-q, Ic-M(a)=p, Pr-N(a)=v, Pl-G=w respectively.
    pos(-p[1], dot(mul(-1, q), j), dot(v, J(q)), dot(u, J(p)))
    pos(-sub(Ue, Z)[1], dot(sub(Te, Zb), J(q)),
        -dot(sub(G, M(a)), J(p)), dot(sub(I0, N(a)), j), dot(sub(V, G), k))
    # The disc support inequality at G gives c <= D(a).
    pos(dot(sub(G, M(a)), k))
    print("normal and tangential projections on the five arcs satisfy the support conditions")


def verify_lower_chord():
    # Inequalities (9). The definition of Ue gives e0 · Ue = 1/2.
    pos(dot(e0, Te)-half, dot(Eminus, Ue)-half, dot(Eminus, Te)-half)
    pos(-dot(p, J(f)), -dot(p, f)-r, -p[1], p[0])
    pos(a-s0, s0, -s0-Ue[1], -s0-Te[1],
        dot(sub(Te, Zs), sub(Ue, Te))-iv("0.00024"))
    h = sub(R0, Zs)
    wedge = dot(h, J(f))*dot(mul(-1, p), f) - dot(h, f)*dot(mul(-1, p), J(f))
    pos(h[1], dot(h, f), wedge-iv("0.126"))
    print("separation inequality for the lower left chord", wedge)


def verify_top():
    # Formula (3) and the parameter ranges of the support points.
    between(D(a), "0.14152", "0.14153")
    between(d0, "0.14106", "0.14107")
    pos(a, b0, c0-a, d0-c0, D(a)-d0, r/3-D(a), r+2*a-r/3)
    # From I to V both coordinates decrease strictly. The derivatives on the
    # curve are checked in verify_curve.
    pos(Aminus[0], Aminus[1], -sub(I0, Q)[0], sub(I0, Q)[1],
        -sub(T, Q)[0], sub(T, Q)[1], -sub(V, G)[0], sub(V, G)[1])
    pos(*sub(T, R), *sub(R, U))
    for t in (I0, T, R, U, V):
        pos(dot(t, Aminus)-iv("0.515"))
    # The rectangle containing Π. The first coordinate of I0 is 0 by symmetry.
    # The smallest projections of v, w, j, k on the rectangle are at V or at (0,V[1]).
    pos(-V[0], V[1], dot(v, V)+half-r, dot(k, V),
        dot(v, I0)+half-r, half-dot(v, I0), dot(w, I0), dot(j, I0))
    # Square-root branches at the circle intersections, and estimates along the straight pieces.
    pos(dot(sub(I0, N(a)), j), dot(sub(I0, Q), k), dot(sub(T, Q), k),
        dot(sub(R, L(c0)), k), dot(sub(R, N(b0)), j),
        dot(sub(U, L(d0)), k), dot(sub(U, N(-b0)), j))
    # The derivative of β along RT towards T is smallest at R; along RU towards U it is largest at U.
    # The derivative of χ along RU towards U is smallest at R; along RT it vanishes at T by tangency.
    pos(dot(sub(R, N(b0)), sub(T, R))-iv("0.0064"),
        dot(sub(R, L(c0)), sub(U, R))-iv("0.0002"),
        dot(sub(U, N(-b0)), sub(R, U))-iv("0.018"))
    between(Bfun(T), "0.0604", "0.0605")
    pos(Bfun(T)-b0, a-Bfun(T))
    for point in (I0, T, R, U):
        pos(1-sq(dot(v, point)+half), 1-sq(dot(w, point)+half))
    print("monotonicity conditions at the top", Bfun(T), dot(v, V)+half)


def verify_symmetries():
    # Direction X^s = angle[X] + s σ, with integer coefficients throughout.
    angle = dict(A=90, B=30, C=330, D=270, E=210, F=150)
    def direction(label):
        return angle[label[0]], {"+": 1, "0": 0, "-": -1}[label[1]]

    def check(theta, sign, identities):
        # For the map α ↦ θ + sign α, the preimage of α is sign (α - θ).
        require(theta % 60 == 0 and sign in (1, -1))
        for new, old in identities:
            x, s = direction(new)
            require(((sign*(x-theta)) % 360, sign*s) == direction(old))

    # The three cases for the lower left chord: reflection in f, rotation by 120°, reflection in w.
    check(300, -1, (("C+", "C-"), ("E+", "A-"), ("F+", "F-"), ("C-", "C+")))
    check(120,  1, (("C+", "E+"), ("E+", "A+"), ("C-", "E-"), ("A-", "C-")))
    check(240, -1, (("C+", "D-"), ("E+", "B-"), ("E0", "B0"), ("C-", "D+")))
    # After an exit through the top: reflection in v.
    check(120, -1, (("C+", "F-"), ("E+", "D-"), ("C-", "F+"), ("B+", "A-")))
    print("normal preimages agree for the three lower-chord placements and the top reflection")


def verify_dual():
    turn = half_angle(iv("67238848628481/1000000000000000"))
    n0, n1, n2 = (rot(turn, z) for z in (u, v, w))
    pos(turn[1], turn[0]-r)
    A, H0 = sub(L(c0), R), sub(L(c0), M(d0))
    lam = det(mul(-1, n2), H0)/det(A, H0)
    mu = det(A, mul(-1, n2))/det(A, H0)
    pos(lam, mu, -H0[1])
    gb, gc = sub(U, N(-b0)), sub(U, L(d0))
    gb, gc = mul(1/dot(gb, j), gb), mul(1/dot(gc, k), gc)
    gx = mul(-lam, A)
    gy = add(S(n0), sub(mul(turn[1], gb), mul(mu*H0[1], gc)))
    dx, dy = dot(gx, sub(U, R)), dot(gy, sub(R, U))
    rx, ry = dot(gx, R), dot(gy, U)
    bound = (dot(S(U), n0)-dot(N(b0), n1)-half
             -lam*(1+dot(A, R))-mu*(1+dot(H0, M(d0))))
    print("multipliers", lam, mu, "end increments", dx, dy, "deviation lower bound", bound)
    print("ray coefficients", rx, ry)
    between(lam, "0.6195", "0.6196")
    between(mu, "0.4314", "0.4315")
    pos(dx-iv("0.0002659"), dy-iv("0.00000000000049"), bound-iv("0.0000000000005"))
    between(rx, "0.321956233859", "0.321956233860")
    between(ry, "2.266058180456", "2.266058180457")


def arc_excess(x, y, center):
    u0, u1 = sub(x, center), sub(y, center)
    si = det(u0, u1)
    pos(dot(u0, u1), si, one-si)
    t = si
    excess = zero
    for m in range(1, 13):
        t = t*si*si
        excess += t*comb(2*m, m)/(4**m*(2*m+1))
    return excess + nonnegative*t*si*si/(1-si*si)


def verify_area():
    chain = [F, H, Ue, Te, Ie, N(a), D0, G, Ic, Z, B, Pr, I0, T, R, U, V, Pl, F]
    polygon = sum(det(x, y) for x, y in zip(chain, chain[1:]))/2
    arcs = [(H, Ue, Z), (Te, Ie, Zb), (G, Ic, M(a)), (Pr, I0, N(a)),
            (I0, T, Q), (V, Pl, G)]
    circles = sum(arc_excess(*arc) for arc in arcs)/2
    curved = verify_curve()-det(U, V)/2
    area = polygon+circles+curved
    print("polygon", polygon, "arcs", circles, "curve", curved)
    print("area of the cover", area)
    between(polygon, "0.84375151432600979", "0.84375151432600980")
    between(circles, "0.00033104447855705", "0.00033104447855706")
    between(curved, "0.00000059449483916", "0.00000059449483917")
    between(area, "0.84408315329940602", "0.844083153299407")
    return area


if __name__ == "__main__":
    verify_dual()
    verify_boundary()
    verify_sprague()
    verify_lower_chord()
    verify_top()
    verify_symmetries()
    verify_area()
