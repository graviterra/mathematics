"""Independent finite tests for the planar sumset theorem. Python 3.11+."""
from functools import lru_cache
from itertools import combinations, product
from math import comb


def grid(p):
    """A point (x,y) has bit x*p+y. Enumerate addition modulo translation."""
    pts = range(p * p)
    full = (1 << (p * p)) - 1
    table = [[1 << (((a // p + b // p) % p) * p + (a % p + b % p) % p)
              for b in pts] for a in pts]

    def general(q):
        for a, b, c in combinations(q, 3):
            x, y = divmod(a, p)
            u, v = divmod(b, p)
            w, z = divmod(c, p)
            if ((u - x) * (z - y) - (v - y) * (w - x)) % p == 0:
                return False
        return True

    @lru_cache(maxsize=2048)
    def shifts(s):
        bits = tuple(i for i in pts if s >> i & 1)
        return tuple(sum(row[i] for i in bits) for row in table)

    def canon(s):
        return min(shifts(s))

    arcs = {canon(sum(1 << i for i in q)) for q in combinations(pts, 4)
            if 0 in q and general(q)}
    assert len(arcs) * p * p == sum(general(q) for q in combinations(pts, 4))
    inputs = [tuple(i for i in pts if m >> i & 1) for m in sorted(arcs)]
    states = arcs
    counts = [len(states)]
    for _ in range(1, p - 1):
        raw = set()
        for s in states:
            t = shifts(s)
            for a, b, c, d in inputs:
                merged = t[a] | t[b] | t[c] | t[d]
                if merged != full:
                    raw.add(merged)
        states = {canon(r) for r in raw}
        counts.append(len(states))
    assert states and min(r.bit_count() for r in states) == p * p - 1
    assert all((r | t) == full for r in states for t in shifts(r)[1:])
    print(f"p={p}: {len(inputs)} input classes, nonfull states {counts}, max holes 1")


def directions(p):
    """Test central coefficient after deletion for all split multisets."""
    count = 0

    def walk(j, left, coeff, pref):
        nonlocal count
        if j == p + 1:
            assert left == 0
            count += 1
            for d in pref:
                if d == p:  # divide by x
                    top = coeff[p]
                else:  # divide by 1 + d*x
                    top = 0
                    for k in range(p):
                        top = (coeff[k] - top * d) % p
                if top:
                    return
            raise AssertionError((p, pref))
        nxt = coeff
        for n in range(min(p, left) + 1):
            if left - n <= p * (p - j):
                walk(j + 1, left - n, nxt, pref + ((j,) if n else ()))
            if j == p:
                nxt = [0] + nxt
            else:
                nxt = [(x + j * y) % p for x, y in zip(nxt + [0], [0] + nxt)]

    walk(0, 2 * p - 1, [1], ())
    assert count == comb(3 * p - 1, p) - (p + 1) * comb(2 * p - 2, p)
    print(f"p={p}: all {count} split direction multisets passed")


def sharp(p):
    box = set(product(range(p - 1), repeat=2))
    diamond = ((1, 0), (-1, 0), (0, 1), (0, -1))
    sums = {((a + c) % p, (b + d) % p) for a, b in box for c, d in diamond}
    assert set(product(range(p), repeat=2)) - sums == {(p - 1, p - 1)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for prime in (3, 5):
        grid(prime)
    for prime in (3, 5, 7):
        directions(prime)
    for prime in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 127):
        sharp(prime)
    print("Sharpness examples passed for 11 primes")

