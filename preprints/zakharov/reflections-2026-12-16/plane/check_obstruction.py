"""Check exact signed and positive identities without using any modular formulas."""
from itertools import product
from random import Random

from check_cover import allowed
from cube_obstruction import obstruction


def verify(colors, v, t, certificate):
    p, rows, y = certificate
    pts = allowed(colors)
    assert v not in {tuple(t*a for a in x) for x in pts}
    assert 0 < len(rows) <= 7 and len({x for x, _, _ in rows}) == len(rows)
    assert all(x in pts and n > 0 and isinstance(n, int) and isinstance(z, int)
               for x, n, z in rows)
    assert sum(n for _, n, _ in rows) + 1 == p
    assert sum(z for _, _, z in rows) == 0
    for i in range(5):
        assert v[i] + t*sum(n*x[i] for x, n, _ in rows) == p*y[i]
        assert v[i] + t*sum(z*x[i] for x, _, z in rows) == y[i]


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for pt in allowed((0, 1, 2, 3, 0, 1)):
        try:
            obstruction((0, 1, 2, 3, 0, 1), tuple(9*x for x in pt), 9)
        except ValueError as err:
            assert "already" in str(err)
        else:
            raise AssertionError("Accepted a duplicate point")
    params = (1, 1, 2, 2, 3, 3), (4, -5, 7, 8, -13), 3
    out = obstruction(*params)
    verify(*params, out)
    print("Colors, numerator, denominator:", *params)
    print("Positive denominator and scaled common average:", out[0], out[2])
    for row in out[1]:
        print("Point, positive count, signed coefficient:", *row)
    rng = Random(54321)
    n, peak = 0, 0
    for colors in product(range(4), repeat=6):
        v = tuple(rng.randrange(-200, 201) for _ in range(5))
        for w, t in [((0,)*5, 1), ((0, 0, 3, 0, 0), 1), (v, 1), (v, 137),
                     (tuple(x*6 for x in v), 42), ((10**70, *v[1:]), 10**35+1)]:
            out = obstruction(colors, w, t)
            verify(colors, w, t, out)
            peak = max(peak, len(out[1]))
            n += 1
    print(f"Verified {n} exact obstructions across all 4096 colorings")
    print(f"Maximum number of old points in the sweep: {peak}")


if __name__ == "__main__":
    main()

