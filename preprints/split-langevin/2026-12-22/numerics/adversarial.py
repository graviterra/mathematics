"""Exact finite checks and a separate high-precision check of the bias constant."""

from collections.abc import Sequence
from fractions import Fraction as Q
from itertools import product
from math import prod

from mpmath import mp, mpf


def check(condition: bool, case: object) -> None:
    if not condition:
        raise ArithmeticError(case)


def solve(a: Q, rs: Sequence[Q], es: Sequence[Q]) -> Q:
    """Eliminate the free velocity variables of the tridiagonal quadratic form."""
    diagonal = [Q(0)] * (len(rs) + 1)
    cross = []
    for i, (r, e) in enumerate(zip(rs, es, strict=True)):
        diagonal[i] += a**2 + r**2 / e
        cross.append(r / e - a)
        diagonal[i + 1] += 1 + 1 / e
    for i in reversed(range(len(rs))):
        check(diagonal[i + 1] > 0, ("pivot", rs, es))
        diagonal[i] -= cross[i] ** 2 / diagonal[i + 1]
    return diagonal[0]


def transfer(a: Q, rs: Sequence[Q], es: Sequence[Q]) -> Q:
    """Propagate two columns in chronological order."""
    p, q, u, v = Q(1), Q(0), Q(0), Q(1)
    for r, e in zip(rs, es, strict=True):
        lft, g = r**2 + e * a**2, (r + a) ** 2
        p, q, u, v = (
            p * lft + q * e,
            p * g + q * (1 + e),
            u * lft + v * e,
            u * g + v * (1 + e),
        )
    return q / v


def mirror(a: Q, t: Q, rs: tuple[Q, ...]) -> tuple[Q, Q]:
    """Compare the two orientations and both range bounds."""
    es = tuple(t * ((1 + a**2) * (1 + r**2) / 2 + 2 * a * r) for r in rs)
    j = solve(a, rs, es)
    y = solve(a, [1 / r for r in rs], [e / r**2 for r, e in zip(rs, es, strict=True)])
    check(j == transfer(a, rs, es), ("precision", a, t, rs))
    d = (1 - a**2) / 2
    upper = (1 / t + d**2) / (y + d) - d
    rem = t * (upper - j) * (y + d)
    n = len(rs)
    check(0 <= rem <= max(a**2, 1 / (1 + t / 2)) ** n, ("rate", a, t, rs))
    if n:
        path = [prod(rs[:i], start=Q(1)) for i in range(n + 1)]
        ratio = (max(path) / min(path)) ** 2
        check(1 - rem <= (4 * n + 1) ** 2 * t * ratio, ("lower", a, t, rs))
        if all(a * e <= 2 * r for r, e in zip(rs, es, strict=True)):
            check(rem * (1 + t * ratio / 2) <= 1, ("upper", a, t, rs))
    return j, upper


def clocks() -> None:
    """Test every prefix and the two degeneracy controls."""
    letters = (Q(1, 3), Q(1), Q(3))
    count = 0
    for a, t in product(
        (Q(0), Q(1, 2), Q(99, 100)), (Q(1, 10**8), Q(1, 49), Q(4, 9), Q(9))
    ):
        intervals: dict[tuple[Q, ...], tuple[Q, Q]] = {(): mirror(a, t, ())}
        for n in range(1, 6):
            for rs in product(letters, repeat=n):
                lo, hi = intervals[rs[:-1]]
                j, upper = intervals[rs] = mirror(a, t, rs)
                check(lo <= j <= upper <= hi, ("nested", a, t, rs))
                count += 1
    print("Exact rational prefixes with nested certificates", count)
    # Erase a suffix at r = a*e.
    a, e = Q(1, 2), Q(2)
    check(solve(a, [Q(1)], [e]) == solve(a, [Q(1), Q(5)], [e, e]), "erasure")
    # A constant normalized variance does not obey the shifted product bound.
    j = solve(a, [Q(1)], [Q(1)])
    d = (1 - a**2) / 2
    gap = 1 + d**2 - (j + d) ** 2
    check(gap < 0, "wrong calibration")
    print("Control with constant normalized variance, one-step gap", gap)


def binary() -> None:
    """Compare each pair at its first unequal ratio."""
    a, low, high = Q(3, 4), Q(1, 2), Q(2)
    n = 7
    count = 0
    for e in (Q(7, 10), Q(5, 3), Q(13, 5)):
        cap = a**2 + high**2 / e
        floor = min((low - a * e) ** 2, (high - a * e) ** 2) / (1 + e + e * cap) ** 2
        words = list(product((low, high), repeat=n))
        vals = [solve(a, rs, [e] * n) for rs in words]
        for i, left in enumerate(words):
            for j in range(i + 1, len(words)):
                k = next(k for k in range(n) if left[k] != words[j][k])
                check(
                    vals[j] - vals[i] > a * (high - low) * floor**k, ("binary", i, j, e)
                )
                count += 1
    print("Exact binary separation comparisons", count)


def bias() -> None:
    """Evaluate the dimensionless curvature and rate integrals."""

    # Conditional switch-hazard score variance, independent of the product likelihood.
    def hazard_score(x: mpf) -> mpf:
        coth = mp.coth(x)
        p = (1 + coth - x / mp.sinh(x) ** 2) / 2
        up = (coth - 1) * (1 - x * (coth + 1)) ** 2
        down = (coth + 1) * (1 - x * (coth - 1)) ** 2
        return p * up + (1 - p) * down

    def curvature(x: mpf) -> mpf:
        h = 1 / mp.sinh(x) ** 2
        return x * h * (1 - x**2 * h)

    with mp.workdps(85):
        grid = [mp.mpf("1e-28"), mp.mpf("0.1"), 1, 4, 16, 50, 100]
        values = [
            mp.quad(hazard_score, grid),
            1 + mp.quad(curvature, grid),
            mp.zeta(3) + mp.mpf(1) / 6,
        ]
        check(max(values) - min(values) < mp.mpf("1e-48"), "bias")
        print("Scaled Fisher information from three formulas", mp.nstr(values[0], 44))
        print(
            "Maximum spread at 85 digits with truncated integrals",
            mp.nstr(max(values) - min(values), 4),
        )


if __name__ == "__main__":
    clocks()
    binary()
    bias()
