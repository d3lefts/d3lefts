"""Compute the exact maximum overlap of an equal-cell rational profile."""
import json
import sys
from fractions import Fraction
from pathlib import Path


def overlaps(heights, denominator):
    n = len(heights)
    # Every coefficient is at most n*D^2. Byte-aligned digits simplify unpacking.
    width = ((n * denominator**2).bit_length() + 7) // 8

    def pack(values):
        return int.from_bytes(b''.join(x.to_bytes(width, 'little') for x in values), 'little')

    product = pack(heights) * pack(denominator - x for x in reversed(heights))
    raw = product.to_bytes((2*n-1)*width, 'little')
    for offset in range(0, len(raw), width):
        yield int.from_bytes(raw[offset:offset+width], 'little')


def verify(path):
    profile = json.loads(Path(path).read_text())
    n, d, h = (profile[key] for key in ('N', 'D', 'H'))
    if type(n) is not int or n < 1 or type(d) is not int or d < 1 or len(h) != n:
        raise ValueError('Invalid dimensions')
    if any(type(x) is not int or not 0 <= x <= d for x in h) or 2*sum(h) != n*d:
        raise ValueError('Invalid heights or mass')
    coefficients = list(overlaps(h, d))
    peak = max(coefficients)
    shifts = [i-n+1 for i, value in enumerate(coefficients) if value == peak]
    for k in shifts:
        direct = sum(h[i]*(d-h[i-k]) for i in range(max(0,k), min(n,n+k)))
        if direct != peak:
            raise ArithmeticError('Direct peak check failed')
    score = Fraction(2*peak, n*d*d)
    print('N, D:', n, d)
    print('Maximizing signed shifts:', shifts)
    print('Peak numerator:', peak)
    print('Exact bound:', score)
    ceiling = -((-score*10**18)//1)
    print('Upper bound rounded upward:', f'{ceiling//10**18}.{ceiling%10**18:018d}')
    return score


if __name__ == '__main__':
    verify(sys.argv[1])
