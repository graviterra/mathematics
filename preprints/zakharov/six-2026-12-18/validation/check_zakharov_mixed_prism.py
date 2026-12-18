"""Exhaust the mixed-prism covering problem at the odd primes through seven.

Only the gap signs and the order of the slots are identified. All sums use
the independent coordinates (x, y, w). See docs/papers/zakharov-descent/mixed-prism.md.
"""

from itertools import product
from math import comb

Triple = tuple[int, int, int]
Shifts = tuple[tuple[int, int], ...]


def prism(gaps: Triple) -> list[Triple]:
    a, b, c = gaps
    return [
        (2, 0, 0), (0, 2, 0), (0, 0, 0),
        (0, 1, a), (0, 1, -a),
        (1, 0, b), (1, 0, -b),
        (1, 1, c), (1, 1, -c),
    ]


def compile_shifts(p: int, gaps: Triple) -> Shifts:
    """Group all allowed source bits by the shift taking them to a target bit."""
    masks: dict[int, int] = {}
    steps = prism(gaps)
    if len({(x % p, y % p, w % p) for x, y, w in steps}) != 9:
        raise ValueError(f"Degenerate prism at {p=} {gaps=}")
    for x, y, w in product(range(p), repeat=3):
        source = (x * p + y) * p + w
        for a, b, c in steps:
            target = (((x + a) % p) * p + (y + b) % p) * p + (w + c) % p
            shift = target - source
            masks[shift] = masks.get(shift, 0) | (1 << source)
    return tuple(masks.items())


def extend(bits: int, shifts: Shifts) -> int:
    result = 0
    for shift, mask in shifts:
        part = bits & mask
        result |= part << shift if shift >= 0 else part >> -shift
    return result


def verify(p: int) -> int:
    """Count sorted lists of p-1 slots, raising on any missing target."""
    gaps = list(product(range(1, (p + 1) // 2), repeat=3))
    tables = [compile_shifts(p, gap) for gap in gaps]
    size = p**3
    full = (1 << size) - 1

    def visit(bits: int, prefix: tuple[int, ...]) -> int:
        left = p - 1 - len(prefix)
        if left == 0:
            if bits != full:
                witness = [gaps[i] for i in prefix]
                raise AssertionError(f"Missing sum at {p=} {witness=} {bits.bit_count()=}")
            return 1
        start = prefix[-1] if prefix else 0
        if bits.bit_count() + 9 > size:
            # Every translate of the negative of the next prism meets this set.
            # Subsequent nonempty summands preserve the full group.
            return comb(len(gaps) - start + left - 1, left)
        return sum(
            visit(extend(bits, tables[i]), prefix + (i,))
            for i in range(start, len(gaps))
        )

    count = visit(1, ())  # The empty sum is the origin.
    expected = comb(len(gaps) + p - 2, p - 1)
    if count != expected:
        raise AssertionError(f"Enumeration mismatch at {p=} {count=} {expected=}")
    return count


if __name__ == "__main__":
    for prime in (3, 5, 7):
        print(f"p={prime}  lists={verify(prime)}  covered={prime**3}/{prime**3}")
