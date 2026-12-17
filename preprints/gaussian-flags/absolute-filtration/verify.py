"""Exact finite checks for the accompanying notes. Run python3 -B verify.py."""
from collections import Counter, defaultdict
from collections.abc import Iterable
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path


def layouts() -> None:
    """Read all spatial fibres and compute the lattice index from the edges."""
    rows = [tuple(map(int, s.split())) for s in
            Path(__file__).with_name("layouts.txt").read_text().splitlines()]
    assert len(rows) == 8 * 42 and all(len(row) == 5 for row in rows)
    names = (3752, 3754, 3756, 3757, 3758, 3760, 3766, 3768)
    for block, name in enumerate(names):
        fibres = defaultdict(list)
        for row in rows[42 * block:42 * (block + 1)]:
            fibres[row[:3]].append(row[3:])
        assert len(fibres) == 14 and all(len(f) == 3 for f in fibres.values())
        triangles = Counter(tuple(sorted(f)) for f in fibres.values())
        assert sorted(triangles.values()) == [6, 8]
        indices = Counter()
        for triangle, count in triangles.items():
            lengths = sorted(gcd(x-z, y-w) for (x, y), (z, w) in combinations(triangle, 2))
            assert lengths == ([1, 1, 2] if block % 2 == 0 else [1, 1, 1] if count == 8 else [2, 2, 2])
            for origin, a, b in permutations(triangle):
                x, y = a[0] - origin[0], a[1] - origin[1]
                z, w = b[0] - origin[0], b[1] - origin[1]
                det = x*w - y*z
                assert det
                # Cramer's coordinates in the intrinsic difference lattice.
                coords = [((i*w - j*z)//det, (j*x - i*y)//det)
                          for i, j in ((0, 0), (x, y), (z, w))]
                assert coords == [(0, 0), (1, 0), (0, 1)]
                # Ambient edges need not be primitive.
                assert abs(det) == (2 if block % 2 == 0 else 1 if count == 8 else 4)
            indices[abs(det)] += count
        assert indices == ({2: 14} if block % 2 == 0 else {1: 8, 4: 6})
        print("layout", name, "ambient index -> fibre count", dict(sorted(indices.items())))


def partitions() -> None:
    # Restricted growth strings enumerate each partition once.
    words = [w for w in product(range(4), repeat=4)
             if all(x <= 1 + max(w[:i], default=-1) for i, x in enumerate(w))]

    def shape(w):
        return tuple(sorted(Counter(w).values(), reverse=True))

    def refines(a, b):
        return all(a[i] != a[j] or b[i] == b[j] for i, j in combinations(range(4), 2))

    assert Counter(map(shape, words)) == {
        (4,): 1, (3, 1): 4, (2, 2): 3, (2, 1, 1): 6, (1, 1, 1, 1): 1}
    balanced = [w for w in words if shape(w) == (2, 2)]
    lines = {}
    for w in words:
        if shape(w) in ((2, 2), (2, 1, 1)):
            lines[w], = [b for b in balanced if refines(w, b)]
    pairs = [(a, b) for a, b in product(words, repeat=2) if refines(a, b)]
    assert len(pairs) == 60
    for a, b in pairs:
        if a in lines and b in lines:
            assert lines[a] == lines[b]
    for perm in permutations(range(4)):
        def act(w, perm=perm):
            v = [w[i] for i in perm]
            return tuple(list(dict.fromkeys(v)).index(x) for x in v)
        assert all(lines[act(w)] == act(line) for w, line in lines.items())

    # All resulting covariances are degree <= 2 in u. Interpolate their
    # coefficients at 0, 1, -1. These are formal evaluations, not variances.
    def values(u):
        half = Q(1, 2)
        variances = (half, half/2, u - 3*u*u/4, half)
        table = {
            (4,): (0, (0, 0, 0, 0)),
            (3, 1): (u, (u, u, 1, 0)),
            (2, 2): (1, (1, 0, 0, 1)),
            (2, 1, 1): (3*half, (3*half, 1, 0, half)),
            (1, 1, 1, 1): (2, (2, 0, 0, 0)),
        }
        out = []
        for a, b in pairs:
            _, left = table[shape(a)]
            entropy, right = table[shape(b)]
            out.append(sum(x*y*v for x, y, v in zip(left, right, variances)) - entropy)
        return out

    for c, plus, minus in zip(*(values(Q(x)) for x in (0, 1, -1))):
        assert (c, (plus-minus)/2, (plus+minus)/2-c) == (0, 0, 0)
    print(len(words), "partitions,", len(pairs), "refining pairs, 24 relabellings, exact covariance coefficients")


def rank(rows: Iterable[tuple[int, ...]], p: int) -> int:
    """Row elimination over Q (p=0) or the prime field."""
    pivots = {}
    for row in rows:
        v = [x % p for x in row] if p else list(map(Q, row))
        for i, x in enumerate(v):
            if not x:
                continue
            if i not in pivots:
                pivots[i] = ([t*pow(x, -1, p) % p for t in v] if p
                             else [t/x for t in v])
                break
            for j, t in enumerate(pivots[i]):
                v[j] -= x*t
                if p:
                    v[j] %= p
    return len(pivots)


def doubling() -> None:
    # The order of iid absolute normal coordinates is uniform and signs
    # are independent. Integer representatives suffice for strict tests.
    assert rank([(2, 1), (0, 1)], 2) == 1
    lines = [(1, 0), (0, 1), (1, 1)]
    bases = [(v, lines[(i+1) % 3]) for i, v in enumerate(lines)]
    single = []
    double = []
    for (b, g), sign in product(permutations((1, 2)), (-1, 1)):
        single.append([[v for v, s in zip(basis, (1, -1)) if sign*b + s*g > 0]
                       for basis in bases])
    for (d, a, b), signs in product(permutations((1, 2, 3)), product((-1, 1), repeat=3)):
        d *= 2 * signs[0]
        a *= signs[1]
        b *= signs[2]
        r, s = abs(a+b), abs(a-b)
        double.append([[
            tuple(x*y for x in basis[i] for y in basis[j])
            for i, j in product(range(2), repeat=2)
            if d + (1-2*i)*r + (1-2*j)*s > 0
        ] for basis in bases])
    counts = Counter(len(event[0]) for event in double)
    assert [Q(counts[i], len(double)) for i in range(5)] == [Q(x, 6) for x in (1, 1, 2, 1, 1)]
    for p in (0, 2, 3, 5, 7, 101):
        for cases, dim, target in ((single, 2, Q(3, 4)), (double, 4, Q(19, 24))):
            for n, expected in enumerate((Q(1, 2), Q(3, 4), target), start=1):
                for ids in combinations(range(3), n):
                    ranks = [rank((v for i in ids for v in case[i]), p) for case in cases]
                    assert Q(sum(ranks), dim*len(cases)) == expected
                    if dim == 4 and n >= 2:
                        assert all(k == n for case, k in zip(cases, ranks) if len(case[0]) == 1)
    print("characteristics 0, 2, 3, 5, 7, 101: tensor event 1/6, pair rank 2 vs triple rank 3, normalized 3/4 -> 19/24")


def fano() -> None:
    points = set(range(1, 8))
    lines = {n: {p for p in points if (p & n).bit_count() % 2 == 0} for n in points}
    assert len(set(map(frozenset, lines.values()))) == 7
    assert all(len(l) == 3 and sum(1 for a, b, c in permutations(l) if a ^ b == c) == 6
               for l in lines.values())
    assert all(len(l & m) == 1 for l, m in combinations(lines.values(), 2))
    assert all(sum({a, b} <= l for l in lines.values()) == 1 for a, b in combinations(points, 2))
    # Repeat GAP.md in every ordered basis. Point and normal coordinates
    # transform contragrediently, so derive the dual basis independently.
    triples = 0
    for x, y, z in permutations(points, 3):
        if x ^ y == z:
            continue
        triples += 1
        X, Y, Z = (next(n for n, l in lines.items() if {a, b} <= l)
                   for a, b in ((y, z), (x, z), (x, y)))
        D, E, F, G = X ^ Y, X ^ Z, Y ^ Z, X ^ Y ^ Z
        assert {X, Y, Z, D, E, F, G} == points
        for a, b, c in ((G, D, Z), (G, E, Y), (G, F, X)):
            assert len(lines[a] & lines[b] & lines[c]) == 1
        for a, b, c, p in ((D, X, Y, z), (E, X, Z, y), (F, Y, Z, x),
                            (D, E, F, x ^ y ^ z)):
            assert lines[a] & lines[b] & lines[c] == {p}
        assert {x, y, z, x ^ y ^ z} <= lines[D] | lines[Z]
        assert x ^ y ^ z not in lines[G]
        assert lines[Z] == {x, y, x ^ y} and z not in lines[Z]
        assert {x ^ y, z, x ^ y ^ z} in lines.values()
    assert triples == 168
    print("Fano plane: all 7 lines and 168 ordered bases meet the incidence tests")



def exterior() -> None:
    """Compute actual ranks in the eight-dimensional exterior algebra at q=1/2."""
    points = range(1, 8)
    lines = {frozenset((x, y, x ^ y)) for x, y in combinations(points, 2)}
    assert len(lines) == 7

    def wedge_rows(x: int) -> list[tuple[int, ...]]:
        # Matrix for left wedge by x, in the basis indexed by bit subsets.
        cols = []
        for mask in range(8):
            col = [0] * 8
            for k in range(3):
                bit = 1 << k
                if x & bit and not mask & bit:
                    col[mask | bit] = (-1) ** ((mask & (bit - 1)).bit_count())
            cols.append(col)
        return list(zip(*cols))

    matrices = {p: wedge_rows(p) for p in points}
    for char in (0, 2):
        def meet(ids, char=char):
            return 1 - Q(rank((v for i in ids for v in matrices[i]), char), 8)

        def join(ids, char=char):
            return Q(rank((v for i in ids for v in zip(*matrices[i])), char), 8)

        assert all(meet([x]) == join([x]) == Q(1, 2) for x in points)
        for x, y in combinations(points, 2):
            assert meet([x, y]) == Q(1, 4) and join([x, y]) == Q(3, 4)
        for x, y, z in combinations(points, 3):
            if x ^ y != z:
                assert meet([x, y, z]) == Q(1, 8)
                assert join([x, y, z]) == Q(7, 8)
        bad = {line for line in lines if meet(line) != Q(1, 4)}
        assert bad == ({frozenset((3, 5, 6))} if char == 0 else set())
        defect = sum(join(l) - meet(l) - Q(1, 2) for l in lines) / 7
        meet_errors, join_errors = [], []
        for line in lines:
            for x in set(points) - line:
                enlarged = line | {x}
                meet_errors.append(meet(enlarged) - meet(line)/2)
                join_errors.append(join(line)/2 + Q(1, 2) - join(enlarged))
        extra = sum(meet_errors) / 28
        assert extra == sum(join_errors) / 28
        assert (defect, extra) == ((Q(1, 28), Q(1, 112)) if char == 0 else (0, 0))
        print("exterior characteristic", char, "spread gain", defect, "outside excess", extra)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that assertions are active")
    layouts()
    partitions()
    doubling()
    fano()
    exterior()
