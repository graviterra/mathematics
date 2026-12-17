"""Exact double-description replay for unrestricted rational extensions of B and C."""

import json
from itertools import product
from math import gcd
from pathlib import Path


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def sumv(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def primitive(v):
    g = gcd(*v)
    assert g
    return tuple(x // g for x in v)


def rank(rows):
    rows = list(rows)
    if not rows:
        return 0
    r = 0
    for j in range(len(rows[0])):
        i = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if i is None:
            continue
        rows[i], rows[r] = rows[r], rows[i]
        a = rows[r]
        for k in range(r + 1, len(rows)):
            b = rows[k]
            if b[j]:
                rows[k] = tuple(a[j] * y - b[j] * x for x, y in zip(a, b))
        r += 1
    return r


def det(m):
    if not m:
        return 1
    return sum((-1)**i * x * det([r[:i] + r[i+1:] for r in m[1:]])
               for i, x in enumerate(m[0]) if x)


def normal(rows):
    return primitive(tuple((-1)**j * det([r[:j] + r[j+1:] for r in rows])
                           for j in range(5)))


def rays(points, endpoint):
    """All extreme rays of {a : a.(v-endpoint) <= 0 for every v}."""
    todo = [sub(v, endpoint) for v in points if v != endpoint]
    rows = []
    for row in todo:
        if rank(rows + [row]) > len(rows):
            rows.append(row)
            if len(rows) == 5:
                break
    assert len(rows) == 5
    active = set()
    for j in range(5):
        a = normal(rows[:j] + rows[j+1:])
        if dot(a, rows[j]) > 0:
            a = tuple(-x for x in a)
        assert dot(a, rows[j]) < 0
        active.add(a)
    # The first five independent inequalities cut out a simplicial cone.
    for row in todo:
        if row in rows:
            continue
        values = {a: dot(a, row) for a in active}
        keep = {a for a in active if values[a] <= 0}
        new = set()
        for u in active - keep:
            for v in keep:
                if values[v] < 0:
                    a = primitive(tuple(values[u]*y - values[v]*x for x, y in zip(u, v)))
                    new.add(a)
        rows.append(row)
        # Non-extreme intersections are redundant.
        active = keep | {a for a in new if rank(r for r in rows if not dot(a, r)) == 4}
    assert all(dot(a, r) <= 0 for a in active for r in todo)
    return active


AXES = [tuple(s * (j == i) for j in range(4)) for i in range(4) for s in (-1, 1)]
SITES = [r for r in product((-1, 0, 1), repeat=4) if sum(map(abs, r)) == 3] + AXES


def data(k):
    path = Path(__file__).with_name('witnesses.json')
    heights = json.loads(path.read_text())[k]['values']
    return [a + (int(h),) for a, hs in zip(SITES, heights, strict=True) for h in hs]


def check_base(k, points):
    base = {v[:4] for v in points}
    assert set(AXES) <= base
    for d in AXES:
        vectors = {sub(v, d) for v in base if dot(v, d) == 1}
        assert rank(v for v in vectors if tuple(-x for x in v) in vectors) == 3
    stable = [v for v in points if k == 1 or v[:4] != AXES[1]]
    assert {v[4] for v in stable if v[:4] == AXES[5]} in ({0, 1}, {2, 3})
    if k == 2:
        assert {v[4] for v in points if v[:4] == AXES[1]} == {1, 2}
        transformed = {(x,y,z,t,2*h-3+y+2*z+5*t) for x,y,z,t,h in points}
        assert all((0,s,0,0,2*u) in transformed and (1,0,s,u,0) in transformed
                   for s, u in product((-1,1), repeat=2))
    for signs in product((-1, 1), repeat=4):
        assert any(sub(signs, d) in base for d in AXES)
        hs = [u[-1] + v[-1] for u, v in product(stable, repeat=2)
              if sumv(u[:4], v[:4]) == signs]
        assert max(hs) - min(hs) >= (3 if signs[0] == -1 else 2)
    for i, d in enumerate(AXES):
        if k == 2 and i == 1:
            continue
        hs = [u[-1] + v[-1] for u, v in product(stable, repeat=2)
              if sumv(u[:4], v[:4]) == sumv(d, d)]
        assert (max(hs) - min(hs)) >= (4 if i < 4 else 2)
        if i >= 4:
            assert max(hs) % 2 == min(hs) % 2 == 0


def check_inside(k, points):
    # Every opposite pair around a double has the same total height.
    heights = {a: [v[4] for v in points if v[:4] == a] for a in SITES}
    assert [len(heights[d]) for d in AXES] == [2]*6 + [1]*2
    t_pairs = {}
    for d in AXES[-2:]:
        t_pairs[d] = {u[4] + v[4] for u, v in product(points, repeat=2)
                      if u[:4] != d and sumv(u[:4], v[:4]) == sumv(d, d)}
        assert len(t_pairs[d]) >= 2
    for a in SITES[:32]:
        forced = set()
        for d in AXES[:6]:
            if dot(d, a) == 1:
                opposite = sub(sumv(d, d), a)
                forced.update(sum(heights[d]) - h for h in heights[opposite])
        assert len(forced) == 1
        if heights[a]:
            assert heights[a] == list(forced)
            continue
        d = next(d for d in AXES[-2:] if dot(d, a) == 1)
        mate, = heights[sub(sumv(d, d), a)]
        sums = t_pairs[d] | {forced.pop() + mate}
        assert min(sums) < 2*heights[d][0] < max(sums)


def endpoints(k, points):
    for i, d in enumerate(AXES):
        if i < 4 and not (k == 2 and i == 1):
            continue
        hs = [u[-1] + v[-1] for u, v in product(points, repeat=2)
              if sumv(u[:4], v[:4]) == sumv(d, d)]
        lo, hi = min(hs)//2, max(hs)//2
        assert max(hs) == 2*hi == 2*lo+2 == min(hs)+2
        assert d+(lo,) in points or d+(hi,) in points
        for delta, h in [(1, lo), (-1, hi)]:
            p = d+(h,)
            extreme = rays(points, p)
            assert d+(0,) in extreme
            cuts = []
            for a in sorted(extreme - {d+(0,)}):
                assert a[4]*delta < 0 and 2 % a[4] == 0
                # The admissible inequality is c.b + k - 2*delta*height <= 0.
                s = 2//abs(a[4])
                cuts.append(tuple(s*x for x in a[:4]) + (-s*dot(a, p),))
            assert cuts
            yield d, delta, p in points, cuts


def check_bounds(k, cuts):
    for d, delta, strict, low in cuts:
        if delta != 1:
            continue
        _, _, strict2, high = next(row for row in cuts if row[:2] == (d, -1))
        assert strict or strict2
        for a, b in product(low, high):
            x, y, z, t, c = sumv(a, b)
            if d == AXES[1]:
                # x-coordinate >= W+2 forces nonnegative sum for W=max(|z|,|t|).
                assert x >= abs(z) + abs(t)
                assert 2*x >= abs(y) - c
            else:
                # At signed max W>=4, -1<=first<=W+1 and |second|<=1.
                coeff = dot(d, (x,y,z,t))*2 - abs(z) - abs(t)
                if k == 2:
                    coeff += min(x, 0)
                assert coeff >= 0 and 4*coeff >= abs(x)+abs(y)-c


def run(k):
    points = data(k)
    assert len(points) == len(set(points)) == 42
    check_base(k, points)
    check_inside(k, points)
    cuts = list(endpoints(k, points))
    print('BC'[k-1], 'cuts', [len(row[-1]) for row in cuts])
    check_bounds(k, cuts)
    candidates = 0
    count = 0
    for b in product(range(-1, 2 if k == 1 else 5), range(-1, 2), range(-3, 4), range(-3, 4)):
        if sum(b)%2 == 0 or max(map(abs, b)) <= 1:
            continue
        if b[0] > 1 + max(abs(b[2]), abs(b[3])):
            continue
        count += 1
        lower, upper = [], []
        for d, delta, strict, planes in cuts:
            if dot(b, d) > 1:
                bound = min(dot(a, b+(1,)) for a in planes) + int(strict)
                if delta > 0:
                    lower.append(bound)
                else:
                    upper.append(-bound)
        for h in range((max(lower)+1)//2, min(upper)//2 + 1):
            q = b+(h,)
            candidates += 1
            stable = [a for a in points if k == 1 or a[:4] != AXES[1]]
            assert any(sub(sumv(a, a), q) in stable for a in stable), q
    print('BC'[k-1], count, 'projections', candidates, 'midpoint contradictions')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    run(1)
    run(2)
