"""Finite checks for the middle-nine exclusions. Standard library, exact arithmetic."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd

ZERO = (0, 0, 0)
TARGETS = ((5, 6), (6, 5), (4, 7), (7, 4), (3, 8), (8, 3))


def add(p, q):
    return tuple(x + y for x, y in zip(p, q, strict=True))


def sub(p, q):
    return tuple(x - y for x, y in zip(p, q, strict=True))


def nine_tables(sites):
    """Project a prismatic nine. Parallel pair differences share a direction."""
    table = {}
    for p, q in combinations_with_replacement(sorted(sites), 2):
        d = sub(q, p)
        length = gcd(*d) or 1
        key = tuple(x//length for x in d)
        table.setdefault(add(p,q), {}).setdefault(key, []).append((p,q))
    for corners in combinations_with_replacement(sites, 3):
        a, b, c = [table[add(p,q)] for p,q in combinations(corners, 2)]
        for line in a.keys() & b.keys() & c.keys():
            for x,y,z in product(a[line], b[line], c[line]):
                yield tuple(sorted(corners + x + y + z))


def fits_lines(points):
    return max(Counter(points).values()) <= 2 and not any(
        sum((u - x) * (b - y) == (v - y) * (a - x) for u, v in points) > 4
        for (x, y), (a, b) in combinations(set(points), 2)
    )


def projected_layers(width, maximum=None):
    """Tables for x+y < width plus one optional prescribed site on x+y = width."""
    sites = [(x, y) for x in range(width) for y in range(width - x)]
    for weights in product(range(3), repeat=len(sites)):
        points = [p for p, n in zip(sites, weights, strict=True) for _ in range(n)]
        if maximum is not None:
            points.append(maximum)
        if len(points) not in (3, 4, 5, 6, 7, 8):
            continue
        if not fits_lines(points):
            continue
        yield points


def planes(a, b):
    middle = [(0, 0), (2, 0), (0, 2), (1, 0), (0, 1), (1, 1)] + [
        (1, 0), (0, 1), (1, 1)
    ]
    for i, j in ((1, 0), (0, 1), (1, 1), (1, -1), (1, 2), (2, 1)):
        def val(p):
            return i * p[0] + j * p[1]

        for u, v in product(set(map(val, a)), set(map(val, b))):
            layer = [(x, y, t) for t, part in enumerate([a, middle, b])
                     for x, y in part if 2 * val((x, y)) == (2 - t) * u + t * v]
            if len(layer) > 9:
                return False
            if len(layer) == 9 and any(sum(col) % 3 for col in zip(*layer, strict=True)):
                return False
    return True


def projected_cases():
    exceptional = []

    def count(left, right, accept=False):
        counts = Counter()
        for a, b in product(left, right):
            if (len(a), len(b)) in TARGETS:
                counts[len(a), len(b)] += 1
                if planes(a, b):
                    assert accept
                    exceptional.append((a, b))
        return counts

    inside = count(projected_layers(2), projected_layers(4), accept=True)
    assert exceptional == [([(0,0), (0,1), (1,0)],
                            [(0,1), (0,2), (1,0), (1,1), (1,1), (1,2), (2,0), (2,1)])]
    outside = Counter()
    for u in (1, 2):
        for i in (u-1, u):
            outside += count(projected_layers(u, (i, u-i)),
                             projected_layers(5-u, (4-i, i-u+1)))
    print("Inside projected pairs screened", dict(inside))
    print("One overrun, projected pairs screened", dict(outside))
    assert min(sum(inside.values()), sum(outside.values())) > 0


def projected_two():
    """Two labels on the short side and nine on the other."""
    pattern = ((0,0), (0,0), (0,2), (0,2), (1,0), (1,1), (1,1), (1,2), (2,1))
    short = ((0,1), (1,0))

    def permute(points, total, order):
        rows = [(x,y,total-x-y) for x,y in points]
        return tuple(sorted((p[order[0]], p[order[1]]) for p in rows))

    expected = {(permute(short, 1, order), permute(pattern, 3, order))
                for order in permutations(range(3))}

    def triangle(width):
        return [(x,y) for x in range(width+1) for y in range(width+1-x)]

    inside = set()
    for u in (0,1):
        for b in set(nine_tables(triangle(4-u))):
            if not fits_lines(b):
                continue
            for a in combinations_with_replacement(triangle(u),2):
                if planes(a,b):
                    inside.add((a,b))
    assert inside == expected

    for u in (1,2,3,4):
        for i in (u-1,u):
            small_max = (i, u-i)
            big_max = (4-i, i-u+1)
            for b in set(nine_tables(triangle(4-u) + [big_max])):
                if b.count(big_max) != 1 or not fits_lines(b):
                    continue
                for pt in triangle(u-1):
                    assert not planes([pt, small_max], b)
    print("Projected two, nine, nine. Symmetric copies", len(inside))


def single_ok(p):
    """p is twice a cross-layer midpoint, in (m,x,y) coordinates."""
    m, x, y = p
    if m > 4 or max(abs(x), abs(y)) <= -m:
        return False
    if m == 4 and abs(abs(x) - abs(y)) >= 4:
        return False
    return min(abs(x), abs(y)) < m or abs(x) + abs(y) < 4


def pair_ok(p, q):
    """No point of pq hides a middle vertex (2,2i,2j)."""
    m, x, y = p
    n, u, v = q
    for i, j in product((-1, 1), repeat=2):
        low, high = 0, 1
        for a, b in ((i*x-m, i*u-n), (j*y-m, j*v-n), (i*x+j*y-4, i*u+j*v-4)):
            # a*t + b*(1-t) >= 0
            if max(a, b) < 0:
                break
            if a < 0:
                high = min(high, Fraction(b, b-a))
            if b < 0:
                low = max(low, Fraction(b, b-a))
        else:
            if low <= high:
                return False
    return True


def allowed_sums():
    return {p for p in product(range(5), range(-9, 10), range(-9, 10))
            if p[0] % 2 == p[1] % 2 == p[2] % 2 and single_ok(p)}


def rectangles(compatible, least=3):
    """Fix the two offending sums r and s and both off-diagonal sums e and f."""
    for r, s in product(compatible, repeat=2):
        if r[1] <= r[0] or s[2] <= s[0] or s not in compatible[r]:
            continue
        common = compatible[r] & compatible[s]
        for e in common:
            f = sub(add(r, s), e)
            if f not in common or f not in compatible[e]:
                continue
            allowed = common & compatible[e] & compatible[f]
            seed_a, seed_b = {ZERO, sub(e, r)}, {r, f}
            a = {sub(z, r) for z in allowed} & {sub(z, f) for z in allowed}
            b = allowed & {sub(z, sub(e, r)) for z in allowed}
            if min(len(a), len(b)) >= least:
                yield seed_a, seed_b, a, b, allowed


def covers(a, b, allowed, na, nb):
    """Every eligible rectangle lies in a pair C,D with C+D inside allowed."""
    neighbors = {p: frozenset(q for q in b if add(p, q) in allowed) for p in a}
    family = {frozenset(b)}
    for row in neighbors.values():
        family |= {d & row for d in family if len(d & row) >= nb}
    for d in family:
        c = {p for p in a if d <= neighbors[p]}
        if len(c) >= na:
            yield c, d


def flat_ok(points):
    for p, q, r in combinations(points, 3):
        x, y, z = sub(q, p)
        i, j, k = sub(r, p)
        normal = (y*k-z*j, z*i-x*k, x*j-y*i)
        if normal == ZERO:
            return False
        if sum(sum(u*v for u, v in zip(sub(w,p), normal, strict=True)) == 0
               for w in points) > 4:
            return False
    return True


def levels_ok(a, b):
    left = Counter(p[0] for p in a)
    right = Counter(p[0] for p in b)
    for i, x in left.items():
        for j, y in right.items():
            if i + j in (2, 4) and (x+y > 5 or (x+y == 5 and (x-y) % 3)):
                return False
    return True


def hidden(points):
    """A point in the relative interior of a segment to a subset barycentre."""
    for p, q in product(points, repeat=2):
        if p == q:
            continue
        for subset in combinations(points - {p, q}, 4):
            if tuple(sum(col) for col in zip(*subset, strict=True)) == tuple(
                6*x-2*y for x, y in zip(p, q, strict=True)
            ):
                return True
    return False


def other_levels(a, b):
    middle = {(0,0,0), (2,2,0), (2,-2,0), (2,0,2), (2,0,-2)}
    middle |= {(1,i,j) for i,j in product((-1,1), repeat=2)}
    for axis in (1, 2):
        def val(p):
            return p[0] + p[axis]

        for u, v in product(set(map(val, a)), set(map(val, b))):
            row = [(t,) + p for t, layer in enumerate((a, middle, b))
                   for p in layer if 2 * val(p) == (2 - t) * u + t * v]
            if len(row) > 9:
                return False
            if len(row) == 9 and any(sum(col) % 3 for col in zip(*row, strict=True)):
                return False
    return True


def both_extensions():
    sums = allowed_sums()
    compat = {p: {q for q in sums if pair_ok(p, q)} for p in sums}
    counts = Counter()
    for seed_a, seed_b, a, b, allowed in rectangles(compat):
        counts["rectangles"] += 1
        for na, nb in TARGETS:
            for c, d in covers(a, b, allowed, na, nb):
                if not (seed_a <= c and seed_b <= d):
                    continue
                for x in combinations(c-seed_a, na-len(seed_a)):
                    for y in combinations(d-seed_b, nb-len(seed_b)):
                        u, v = seed_a | set(x), seed_b | set(y)
                        if not levels_ok(u, v):
                            continue
                        counts["levels"] += 1
                        z = {add(p,q) for p,q in product(u,v)}
                        if not all(z <= compat[p] for p in z):
                            continue
                        counts["pairwise"] += 1
                        if not (flat_ok(u) and flat_ok(v)):
                            continue
                        counts["flats"] += 1
                        assert hidden(u) or hidden(v) or not other_levels(u, v)
    print("Both overruns, grid size", len(sums), "trials including repeats", dict(counts))
    assert counts["levels"] > 0


def exceptional_two():
    sums = allowed_sums()
    compat = {p: {q for q in sums if pair_ok(p, q)} for p in sums}
    count = 0
    for left, right, a, b, allowed in rectangles(compat, least=2):
        for c,d in covers(a,b,allowed,2,9):
            if not (len(d) >= 9 and left <= c and right <= d):
                continue
            for nine in nine_tables(d):
                v = set(nine)
                if len(v) < 9 or not right <= v:
                    continue
                for extra in combinations(c-left, 2-len(left)):
                    u = left | set(extra)
                    z = {add(p,q) for p,q in product(u,v)}
                    if not levels_ok(u,v) or not other_levels(u,v):
                        continue
                    if all(z <= compat[p] for p in z):
                        count += 1
                        assert any(tuple(-t for t in p) in z for p in z)
    print("Exceptional two, nine, nine. Hidden apex trials", count)
    assert count > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    projected_cases()
    both_extensions()
    projected_two()
    exceptional_two()
    print("All candidates excluded")
