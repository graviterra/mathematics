"""Direct sumsets, independent shift enumeration and an affine invariant."""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, isqrt


def points(gaps, midpoint):
    """Return two plane entries, x, y, and the height."""
    if len(gaps) != (15 if midpoint else 7) or not all(gaps):
        raise ValueError("Wrong gap data")
    axes = ((-1, 0), (1, 0), (0, -1), (0, 1))
    for i in range(3):
        u = tuple(int(i == j) for j in range(2))
        # In the translated model double both plane coordinates to clear halves.
        q = tuple(2 * t - 1 for t in u)
        base = tuple(-t if midpoint else 2 * t for t in u)
        for x, y in product((-1, 1), repeat=2):
            yield (*q, x, y, 0)
        for s in (-1, 1):
            yield (*q, 0, 0, s * gaps[5 * i if midpoint else i])
            for j, (x, y) in enumerate(axes):
                yield (*base, x, y, s * gaps[5 * i + 1 + j if midpoint else 3 + j])


def check_ratios():
    primes = (101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167)
    assert all(n % k for n in primes for k in range(2, isqrt(n) + 1))
    pts = list(points((40,) + primes, True))
    assert len(set(pts)) == len(pts) == 42
    lines = defaultdict(list)
    for a, b in combinations(pts, 2):
        diff = tuple(t - u for t, u in zip(a, b, strict=True))
        step = gcd(*diff)
        if next(x for x in diff if x) < 0:
            step = -step
        lines[tuple(x // step for x in diff)].append(abs(step))
    recovered = {
        Fraction(x, y)
        for sizes in lines.values()
        for x, y in product(sizes, repeat=2)
        if x > 2 * y
    }
    assert recovered == {Fraction(n, 40) for n in primes}
    print("Recovered", len(recovered), "independent ratios from", len(lines), "directions")


def check_shifts(p):
    valid = set()
    for a, b in product(range(p), repeat=2):
        disp = a, b, (-a - b) % p
        if all(sum(q * r % p for r in disp) == 2 * p for q in range(1, p, 2)):
            valid.add(disp)
    assert valid == set(permutations(((p + 1) // 2, (p + 1) // 2, p - 1)))
    return p * p


def build_shifts(p):
    # One bit for each field vector, packed with coordinate zero least significant.
    full = (1 << p**5) - 1
    shifts = {}
    for i in range(5):
        stride = p**i
        repeat = full // ((1 << (p * stride)) - 1)
        for k in range(1, p):
            low = ((1 << ((p - k) * stride)) - 1) * repeat
            shifts[i, k] = low, full ^ low, k * stride, (p - k) * stride
    return full, shifts


def cover(p, full, shifts, pts):
    pts = [tuple(x % p for x in row) for row in pts]
    assert len(set(pts)) == len(pts) == 42
    moves = [[shifts[i, k] for i, k in enumerate(row) if k] for row in pts]
    board = 1
    for length in range(1, p):
        nxt = 0
        for move in moves:
            shifted = board
            for lo, hi, rise, fall in move:
                shifted = ((shifted & lo) << rise) | ((shifted & hi) >> fall)
            nxt |= shifted
        board = nxt
        if length == 1:
            assert board == sum(1 << sum(t*p**i for i, t in enumerate(row)) for row in pts)
        assert (board == full) == (length == p - 1)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_ratios()
    primes = [p for p in range(3, 102, 2) if all(p % i for i in range(2, isqrt(p) + 1))]
    print("Shift test:", sum(map(check_shifts, primes)), "displacements over", len(primes), "primes")
    for p in (3, 5, 7, 9, 11, 13, 15, 17, 19):
        full, shifts = build_shifts(p)
        for midpoint, n in [(True, 15), (False, 7)]:
            if p <= 5:
                cases = product(range(1, p // 2 + 1), repeat=n)
            else:
                units = [a for a in range(1, p) if gcd(p, a) == 1]
                cases = [(1,) * n, tuple(units[i % len(units)] for i in range(n))]
            total = 0
            for gaps in cases:
                cover(p, full, shifts, points(gaps, midpoint))
                total += 1
            assert total == ((p // 2)**n if p <= 5 else 2)
            print("p", p, "gaps", n, "assignments", total, "all targets first covered at", p - 1)


if __name__ == "__main__":
    main()
