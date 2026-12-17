"""Return a positive and a signed affine expression for the very same point."""
from collections import Counter
from math import gcd
from operator import index

from cube_cover import witness


def obstruction(colors, numerator, denominator=1):
    """Rule out adding numerator/denominator to this template in rational space.

    Returns p, a list of (old point, positive multiplicity, signed coefficient)
    and the common average times denominator. Include the proposed point with
    multiplicity one and signed coefficient one. Divide positive counts by p.
    """
    colors = tuple(map(index, colors))
    v = tuple(map(index, numerator))
    t = index(denominator)
    if t <= 0 or len(v) != 5:
        raise ValueError("Provide five integer numerators and a positive denominator")
    common = gcd(t, *v)
    t //= common
    v = tuple(a // common for a in v)
    half = 2
    last = None
    while True:
        p = 1 + t*half
        pts = Counter()
        for x, n in witness(p, colors, tuple(a*half for a in v)):
            pts[x] += n
        # With an existing label, odd-modulus hollowness forces every
        # summand to equal that label. Check after reducing the fraction.
        if t == 1 and v in pts:
            raise ValueError("Proposed point is already in the template")
        total = tuple(v[i] + t*sum(x[i]*n for x, n in pts.items()) for i in range(5))
        if any(a % p for a in total):
            raise ArithmeticError("Cover missed the prescribed residue")
        avg = tuple(a // p for a in total)
        if last is not None:
            counts, y = last
            if counts.keys() == pts.keys() and y == avg:
                rows = tuple((x, n, 2*n-pts[x]) for x, n in sorted(counts.items()))
                return (p+1)//2, rows, tuple(a*common for a in y)
        last = pts, avg
        half *= 2

