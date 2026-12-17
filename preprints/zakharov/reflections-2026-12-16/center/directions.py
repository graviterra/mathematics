"""Small integer checks on thirteen ternary directions in dimension five."""

from itertools import combinations, product

from covers import GRID, dimension


def needs_check(rows):
    """Could every row have at most three doubled classes in its contraction?"""
    for first in rows:
        projected = {min(u, u ^ first) for u in rows} - {0}
        if not 9 <= len(projected) <= 10:
            return False
        for second in projected:
            lifted = {min(u, u ^ second, u ^ first, u ^ second ^ first) for u in projected}
            if len(lifted - {0}) > 6:
                return False
    return True


def binary():
    basis = (1, 2, 4, 8, 16)
    rest = [v for v in range(1, 32) if v not in basis]
    count = 0
    for other in combinations(rest, 8):
        assert not needs_check(basis + other), other
        count += 1
    assert count == 1_562_275
    print(count, "binary lists checked, none survive without four doubles")


def orient(v):
    return max(v, tuple(-x for x in v))


def forbidden(a, b, active):
    for sign in (-1, 1):
        z = tuple(x + sign*y for x, y in zip(a, b, strict=True))
        if orient(z) in active:
            return True
    return False


def count_doubled(active, need):
    later = {
        a: {b for b in active if a < b and not forbidden(a, b, active)}
        for a in active
    }

    def visit(selected, remaining):
        if len(selected) == need:
            ids = [GRID.index(v) for v in selected]
            return int(dimension([GRID.index((0,)*5)] + ids) <= 4)
        if len(selected) + len(remaining) < need:
            return 0
        return sum(visit(selected + [a], remaining & later[a]) for a in remaining)

    return visit([], active)


def lines(missing):
    allowed = set(combinations(range(5), 2)) - set(missing)
    directions = {
        p for p in product((-1, 0, 1), repeat=5)
        if p > (0,)*5 and all(abs(p[i]-p[j]) <= 1 for i, j in allowed)
    }
    assert len(directions) in (33, 34)
    cases = 0
    for absent in [None, *sorted(directions)]:
        active = directions - {absent}
        need = 43 - len(active)
        if need <= 10:
            assert count_doubled(active, need) == 0
            cases += 1
    print(missing, len(directions), "directions,", cases, "occupancy cases, none survive")


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    binary()
    lines([(0, 1), (0, 2)])
    lines([(0, 1), (2, 3)])


if __name__ == "__main__":
    main()
