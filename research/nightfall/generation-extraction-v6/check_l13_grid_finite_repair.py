"""Exact finite branch of the L13 repaired reciprocal-grid bound."""
from math import prod

def check() -> None:
    checked, equalities = 0, []
    for d in range(2, 192):
        cube = d**3
        for i in range(1, d + 1):
            pairs = [(j*j*cube, abs(i*i - j*j)*cube - 2*i*i*j*j)
                     for j in range(1, d + 1) if j != i]
            assert all(den > 0 for _, den in pairs), (d, i)
            numerator = prod(num for num, _ in pairs)
            twice_denominator = 2*prod(den for _, den in pairs)
            assert numerator <= twice_denominator, (d, i)
            if numerator == twice_denominator:
                equalities.append((d, i))
            checked += 1
    assert checked == 18335 and equalities == [(2, 1)]
    print(f"{checked} exact cases; equalities: {equalities}")

if __name__ == "__main__":
    check()
