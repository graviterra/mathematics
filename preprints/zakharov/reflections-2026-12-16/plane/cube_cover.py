"""Construct p−1 summands for any target of the cube family, p odd."""
from itertools import accumulate, pairwise
from operator import index

AXES = range(3)
D = 3  # internal code, shifts are indexed from 0


def row(i, s, n, j=None):
    return [(i, s, n, j)] if n else []


def budget(p, u, r, pairs, i, odd):
    x, y = pairs[i]
    P = (p - 1)//2
    h = P + r[i]//2
    g = 2*P - h

    def pure(t):
        if t == D:
            a = p - u[0]
            return a + (a - odd) % 2
        v, w = [u[j] for j in AXES if j != t]
        return max(1, p - 2*min(v, w)) if odd else 2*(p - max(v, w))

    def split(n, d=None):
        k = min(h, n)
        return row(i, 1, k, d) + row(i, -1, n-k, d)

    if x == y:
        return split(pure(x), 0 if x == D else None)
    if pure(x) <= h:
        return row(i, 1, pure(x), 0 if x == D else None)
    if pure(y) <= g:
        return row(i, -1, pure(y), 0 if y == D else None)
    assert g > 0
    if D in (x, y):
        assert not odd and u[2] >= P
        j = 2 if u[2] == P else min(x, y)
        return row(i, 1, 1, j if x == D else None) + row(i, -1, 1, j if y == D else None)
    other = 3-x-y
    if odd:
        assert other == 2 and u[2] < P
        return split(p - 2*u[2])
    if other != 2:
        return split(2*(p-u[other]))
    return row(i, 1, 1) + row(i, -1, 1)


def plan(p, u, r, pairs):
    """Nonempty groups of centers (axis, sign, count, doubled index or None)."""
    A, B, C = u
    a, b = p - A, p - B
    P = (p - 1) // 2
    if sum(u) == p - 1:
        return []
    assert sum(u) == 2*p - 1
    if b >= 2:
        # Avoid two interior center groups with six unrelated corner cuts.
        k = a + a % 2
        if C >= P and r[1] > 0 and r[2] <= p-1-k:
            for s, t in zip((1, -1), pairs[0], strict=True):
                if t != D:
                    return row(0, s, 1)
            return row(0, 1, k, 0)
        if r[1] <= p - 1 - 2*b:
            return budget(p, u, r, pairs, 2, 0)
        if r[1] > max(1, p - 2*C, a + (a+1) % 2):
            return budget(p, u, r, pairs, 0, 1)
        assert B == C and r[1] == a and a % 2 == 0
        for s, t in zip((1, -1), pairs[0], strict=True):
            if t != D:
                return row(0, s, 1)
        if r[2] <= 2*b - 2:
            return budget(p, u, r, pairs, 0, 0)
        t = pairs[1][1]
        if t == D:
            return row(0, 1, a-1, 0) + row(1, -1, 2, 0)
        j = 1 if t == 0 else 0
        return row(0, 1, 1, j) + row(1, -1, 2*(p - u[j] - 1))

    assert u == (p-1, p-1, 1)
    if p == 3:
        if r[1] == 0:
            return row(2, 1, 1+r[2]//2) + row(2, -1, 1-r[2]//2)
        return row(0, 1, 1)
    if r[1] == 0:
        h = P + r[2]//2
        g = 2*P - h
        x, y = pairs[2]
        if x != D:
            return row(2, 1, 2)
        if y == D:
            return row(2, 1, h, 2) + row(2, -1, g, 2)
        if g >= 2:
            return row(2, -1, 2)
        if g == 0:
            return row(2, 1, p-1, 2)
        n = 1 if y == 2 else P - (P+1) % 2
        return row(2, 1, n, 2) + row(2, -1, 1)

    x, y = pairs[0]
    if x in (2, D):
        return row(0, 1, 1, 0 if x == D else None)
    if r[0] <= p-3 and y in (2, D):
        return row(0, -1, 1, 0 if y == D else None)
    if r[2] <= p-3:
        return row(0, 1, 2)
    if r[1] == p-1:
        n = min(p-2, P + r[0]//2)
        return row(0, 1, n) + row(0, -1, p-2-n)
    if pairs[2][0] != D:
        return row(2, 1, 2)
    if r[0] > 0:
        return row(2, 1, 1, 0)
    z = pairs[1][1]
    if z == D:
        return row(0, 1, 1) + row(1, -1, 2, x)
    if z == 2:
        return row(1, -1, 1) + row(2, 1, 1, 2)
    return (row(1, -1, p-r[1]-1) + row(0, 1, r[1]//2)
            + row(0, -1, r[1]//2 - 1))


def witness(p, colors, target):
    """Return ((point, multiplicity), ...) without a loop of length p.

    Colors in order +x,-x,+y,-y,+z,-z, 0 for doubled and 1..3 for shifts.
    Target in original coordinates, transverse pair first.
    """
    p = index(p)
    colors = tuple(map(index, colors))
    if p < 3 or p % 2 == 0 or len(colors) != 6 or any(t not in range(4) for t in colors):
        raise ValueError("Expected an odd modulus ≥3 and six colors in 0..3")
    x, y, b1, b2, b3 = map(index, target)
    inv2 = (p+1)//2
    v = tuple(t*inv2 % p for t in (-2-x-y, x, y))
    order = sorted(AXES, key=v.__getitem__, reverse=True)
    u = tuple(v[i] for i in order)
    even = [2*((t*inv2+p//2) % p-p//2) for t in (b1, b2, b3)]
    axes = sorted(AXES, key=lambda i: abs(even[i]))
    signs = [-1 if even[i] < 0 else 1 for i in axes]
    r = tuple(abs(even[i]) for i in axes)

    def color(i, s):
        k = colors[2*axes[i] + (s*signs[i] < 0)]
        return D if k == 0 else order.index(k-1)

    pairs = [(color(i, 1), color(i, -1)) for i in AXES]
    rows = plan(p, u, r, pairs)
    counts = list(u)
    m = p - 1
    b = list(r)
    groups = []
    d = 0
    for i, s, n, j in rows:
        assert n > 0
        m -= n
        b[i] -= s*n
        t = color(i, s)
        if t == D and p == 3:
            # Modulo 3 all four options coincide. Treat D as S1 in the
            # allocation and use the resulting vertex index in the D triangle.
            t = 0
        if t == D:
            d += n
            shift = tuple(1 - 2*(k == j) for k in AXES)
        else:
            shift = tuple(inv2*(3*(k == t)-1) for k in AXES)
        counts = [(counts[k] - n*shift[k]) % p for k in AXES]
        groups.append((i, s, n, j, t))
    assert m >= 0 and sum(counts) == p - 1 - d
    plus = [((t+m)*inv2) % p for t in b]
    assert max(plus) <= m
    stops = list(accumulate(counts))
    offset = 0
    result = []

    def emit(t, j, base, mult):
        if t == D:
            triple = [2 - 4*(k == j) for k in AXES]
        else:
            triple = [2*(k == j) + (3*(k == t)-1 if t is not None else 0) for k in AXES]
        b0 = [0]*3
        for k in AXES:
            b0[axes[k]] = base[k]*signs[k]
        result.append(((triple[order.index(1)], triple[order.index(2)], *b0), mult))

    for i, s, n, j, t in groups:
        loc = [s*(k == i) for k in AXES]
        if t == D:
            emit(t, j, loc, n)
            continue
        for k in AXES:
            lo, hi = max(offset, stops[k]-counts[k]), min(offset+n, stops[k])
            if hi > lo:
                emit(color(i, s), k, loc, hi-lo)
        offset += n
    assert offset + m == stops[-1]
    ends = sorted({0, m, *plus, *(e-offset for e in stops if e >= offset)})
    for lo, hi in pairwise(ends):
        j = next(k for k in AXES if stops[k] > offset+lo)
        emit(None, j, [1 if lo < e else -1 for e in plus], hi-lo)
    return tuple(result)

