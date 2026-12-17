#!/usr/bin/env python3
"""Checker B, written separately from checker A and sharing no code with it.
Covers every patch subcell by its own quadtree of boxes and bounds each box with
Python integers/Fractions for the piecewise chord and decimal arithmetic rounded
upward for the integrals (logarithms padded by an explicit error term).
Usage: python3 -I checkB.py TABLE PATCH [workers]"""
import sys, os, json
from hashlib import sha256
from fractions import Fraction as F
from decimal import Decimal as Dec, getcontext, localcontext, ROUND_CEILING, ROUND_FLOOR
from concurrent.futures import ProcessPoolExecutor
from math import gcd

NC, DD = 96, 256
Z = 4                              # all coordinates are multiplied by Z to stay integral
L = NC*DD*Z
LAMBDA_NUM = 100000073            # lambda = LAMBDA_NUM/1e8, heights 1e-5 -> unit 1e-13
UNIT = 10**13
PI_LOW = F(314159265, 10**8)
BOUND = 1 - F(1, 10**8)
PREC = 40
PAD = Dec(10)**-30                 # covers the error of each decimal ln (<= 1 ulp ~ 1e-38)

def fail(msg):
    raise SystemExit('FAIL: '+msg)

def read(table, patch):
    raw = open(table, 'rb').read()
    if sha256(raw).hexdigest() != 'f1a6d53554df77e30b2fc91056174dcd0058b105259b0fb18fa77b19f2109a8c':
        fail('table digest')
    nums = [int(s) for s in raw.split()]
    rows = [nums[1+NC*i:1+NC*(i+1)] for i in range(NC)]
    pt = json.load(open(patch, 'rb'))
    return rows, pt

def setup(rows, pt):
    global CELLS, PATCH, G, SIDE0
    G = pt['G']; SIDE0 = pt['box']
    CELLS = [(Z*DD*i, Z*DD*(i+1), Z*DD*j, Z*DD*(j+1), rows[i][j]*LAMBDA_NUM)
             for i in range(NC) for j in range(NC) if rows[i][j] > 0]
    PATCH = [tuple(int(v) for v in t) for t in pt['patch']]

def subcell(a, b):
    w = Z*DD//G
    return (Z*90*DD+w*a, Z*90*DD+w*(a+1), Z*90*DD+w*b, Z*90*DD+w*(b+1))

def transform(rect, swap, flip):
    x0, x1, y0, y1, v = rect
    if flip:
        y0, y1 = L-y1, L-y0
    if swap:
        x0, x1, y0, y1 = y0, y1, x0, x1
    return (x0, x1, y0, y1, v)

def tpoint(p, swap, flip):
    x, y = p
    if flip: y = L-y
    if swap: x, y = y, x
    return (x, y)

# charts: (swap, flip). Each covers slopes 0<m<1 of one quarter of the directions.
CH = [(False, False), (True, False), (False, True), (True, True)]

def corner_map(rects):
    acc = {}
    for x0, x1, y0, y1, v in rects:
        for (x, y, s) in ((x0, y0, -1), (x1, y1, -1), (x1, y0, 1), (x0, y1, 1)):
            acc[(x, y)] = acc.get((x, y), 0) + s*v
    return [(x, y, c) for (x, y), c in acc.items() if c != 0]

def chord_pieces(cs, P, C):
    """Return list of (m_left, m_right, a, b) with majorant chord_x = a + b/m."""
    X, Y = P
    start_a = 0; start_b = 0; ev = {}
    for x, y, c in cs:
        ref = P if c > 0 else C
        u = x - ref[0]; w = ref[1] - y          # term c*[m*u + w]_+/m at the reference point
        A = c*(x - X); B = c*(Y - y)            # coefficients evaluated at P
        if w == 0:
            if c < 0: fail('centre on a grid line')
            if u > 0: start_a += A; start_b += B
            continue
        on0 = w > 0
        if on0: start_a += A; start_b += B
        if u != 0:
            mk = F(-w, u)
            if 0 < mk < 1:
                d = ev.setdefault(mk, [0, 0])
                s = 1 if u > 0 else -1     # u>0: switches on as m grows
                d[0] += s*A; d[1] += s*B
    if start_b != 0: fail('pole')
    out = []; a, b = start_a, start_b; left = F(0)
    for mk in sorted(ev):
        out.append((left, mk, a, b)); a += ev[mk][0]; b += ev[mk][1]; left = mk
    out.append((left, F(1), a, b))
    return out

def dec(fr, rnd):
    with localcontext() as cx:
        cx.prec = PREC; cx.rounding = rnd
        return Dec(fr.numerator)/Dec(fr.denominator)

def kink_data(m):
    """Decimal enclosures for a breakpoint m>0: m (down, up), 1/m (down, up), ln m (down, up)."""
    with localcontext() as cx:
        cx.prec = PREC
        cx.rounding = ROUND_FLOOR
        mdn = Dec(m.numerator)/Dec(m.denominator); idn = Dec(m.denominator)/Dec(m.numerator)
        cx.rounding = ROUND_CEILING
        mup = Dec(m.numerator)/Dec(m.denominator); iup = Dec(m.denominator)/Dec(m.numerator)
        lg = Dec(m.numerator).ln() - Dec(m.denominator).ln()   # each ln within 1 ulp
    return (mdn, mup, idn, iup, lg - PAD, lg + PAD)

ZERO_DATA = (Dec(0), Dec(0), None, None, None, None)

def integral_up(pieces):
    """Upper bound for the sum over pieces of int_l^r (a+b/m)^2 dm."""
    tot = Dec(0)
    cache = {}
    def kd(m):
        if m == 0: return ZERO_DATA
        if m not in cache: cache[m] = kink_data(m)
        return cache[m]
    with localcontext() as cx:
        cx.prec = PREC; cx.rounding = ROUND_CEILING
        for l, r, a, b in pieces:
            if r <= l: fail('order')
            L_, R_ = kd(l), kd(r)
            aa = Dec(a*a)
            tot += aa*(R_[1] - L_[0])                 # a^2 (r-l), r-l rounded up
            if b:
                if l == 0: fail('pole interval')
                bb = Dec(b*b)
                tot += bb*(L_[3] - R_[2])             # b^2 (1/l - 1/r), rounded up
                lo = R_[4] - L_[5]; hi = R_[5] - L_[4]  # ln(r/l) in [lo, hi]
                ab2 = Dec(2*a*b)
                if ab2 > 0:
                    tot += ab2*hi
                else:
                    tot += ab2*max(lo, Dec(0))        # ln(r/l) > 0 and ab2 <= 0
    return tot

def box_value(chart_cs, box):
    x0, x1, y0, y1 = box
    if (x0+x1) % 2 or (y0+y1) % 2: fail('centre not integral')
    C = ((x0+x1)//2, (y0+y1)//2)
    best = None
    for P in ((x0, y0), (x1, y0), (x0, y1), (x1, y1)):
        s = Dec(0)
        for (sw, fl), cs in zip(CH, chart_cs):
            s += integral_up(chord_pieces(cs, tpoint(P, sw, fl), tpoint(C, sw, fl)))
        best = s if best is None or s > best else best
    return F(best)

def job(k):
    rects = CELLS + [subcell(a, b)+(e*10**8,) for a, b, e in PATCH[:k+1]]
    chart_cs = [corner_map([transform(r, sw, fl) for r in rects]) for sw, fl in CH]
    sx0, sx1, sy0, sy1 = subcell(*PATCH[k][:2])
    s = Z*SIDE0
    stack = [(x, x+s, y, y+s) for x in range(sx0, sx1, s) for y in range(sy0, sy1, s)]
    worst = F(0); count = 0
    while stack:   # quadtree: a failing box is replaced by its four quarters
        bx = stack.pop(); count += 1
        r = 3*box_value(chart_cs, bx)/(L*UNIT)**2/PI_LOW**2
        if r < BOUND:
            worst = max(worst, r); continue
        half = (bx[1]-bx[0])//2
        if 2*half != bx[1]-bx[0] or half < Z//2: fail('subcell %d: box %s bound %s' % (k, bx, float(r)))
        stack += [(bx[0]+i*half, bx[0]+(i+1)*half, bx[2]+j*half, bx[2]+(j+1)*half) for i in (0, 1) for j in (0, 1)]
    return k, worst, count

def main():
    rows, pt = read(*sys.argv[1:3])
    setup(rows, pt)
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    if len({(a, b) for a, b, _ in PATCH}) != len(PATCH): fail('repeated subcell')
    if not all(0 <= a < G and 0 <= b < G and e > 0 for a, b, e in PATCH): fail('patch entries')
    if (DD//G) % SIDE0: fail('box size')
    worst = F(0); n = 0
    with ProcessPoolExecutor(workers, initializer=setup, initargs=(rows, pt)) as ex:
        idx = [int(os.environ['ONLY'])] if os.environ.get('ONLY') else range(len(PATCH))
        for k, w, c in ex.map(job, idx):
            worst = max(worst, w); n += c
            print('B %3d  boxes %3d  bound %.10f  PASS' % (k, c, float(w)), flush=True)
    mass = F(LAMBDA_NUM, 10**8)*F(sum(map(sum, rows)), NC*NC*10**5) + F(sum(e for _, _, e in PATCH), 10**5*(NC*G)**2)
    if os.environ.get('ONLY'):
        print('PARTIAL RUN (one subcell): no claim'); return
    print('Checker B: %d subcells, %d boxes, worst %.10f < 1-1e-8' % (len(PATCH), n, float(worst)))
    print('MASS', mass)

if __name__ == '__main__':
    main()
