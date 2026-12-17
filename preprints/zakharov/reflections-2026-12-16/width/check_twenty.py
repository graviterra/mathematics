"""Sharp twenty-label bound for three independent ternary readings in dimension four."""
from collections import Counter
from itertools import combinations, permutations, product
from fractions import Fraction
from math import gcd
from pathlib import Path
import json


V = list(product((-1, 0, 1), repeat=3))
SCALE = 1_000_000


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def sub(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def cross(a, b):
    return tuple(a[i-2]*b[i-1] - a[i-1]*b[i-2] for i in range(3))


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
        for k in range(r+1, len(rows)):
            b = rows[k]
            if b[j]:
                rows[k] = tuple(a[j]*x - b[j]*y for x, y in zip(b, a, strict=True))
        r += 1
    return r


def dim(points):
    return rank(sub(p, points[0]) for p in points[1:])


def primitive(a):
    return tuple(x // gcd(*a) for x in a)


def normals():
    rows = set()
    for a, b in combinations(V, 2):
        n = cross(a, b)
        if any(n):
            rows.add(tuple(sorted(map(abs, primitive(n)))))
    assert rows == {(0,0,1), (0,1,1), (1,1,1), (1,1,2)}
    return sorted({primitive(cross(a, b)) for a, b in combinations(V, 2)
                   if any(cross(a, b))})


def fractions():
    assert max(abs(dot(a, cross(b, c))) for a, b, c in combinations(V, 3)) == 4
    return sorted({f for q in (1,2,3,4)
                   for f in product(range(0, 12, 12//q), repeat=3)
                   if rank(v for v in V if dot(f, v) % 12 == 0) == 3})


def charts():
    residues = fractions()
    assert len(residues) == 25
    for a, c in product(residues, repeat=2):
        r = tuple(u % 12 for u in sub(c, a))
        for w in product(*(range(u, 49, 12) for u in r)):
            x, y, z = w
            if not (x >= y >= z and x-z <= 24 and y-z <= 12
                    and min(z, y+z-x) <= 12 and x <= 12+y+z):
                continue
            b = tuple(i+j for i, j in zip(a, w, strict=True))
            yield a, b


def canonical(a, b):
    w = sub(b, a)
    for pi in permutations(range(3)):
        if tuple(w[i] for i in pi) != w:
            continue
        for signs in product(*[(1,) if j else (-1,1) for j in w]):
            for v in (a, tuple(-x for x in b)):
                if tuple((s*v[i]) % 12 for i, s in zip(pi, signs)) < a:
                    return False
    return True


def template(a, b):
    return [v+(h,) for v in V
            for h in range((dot(a, v)+11)//12, 2+dot(b, v)//12)]


def check_reductions(entries, reps):
    """Check every discarded chart by an explicit affine bijection to a kept chart."""
    kept = set(reps)
    for a, b in entries:
        if (a,b) in kept:
            continue
        w = sub(b, a)
        candidates = []
        for pi in permutations(range(3)):
            for signs in product((-1,1), repeat=3):
                if tuple(s*w[i] for s,i in zip(signs,pi)) != w:
                    continue
                for flip in (False, True):
                    raw = tuple(s*(-b[i] if flip else a[i]) for s,i in zip(signs,pi))
                    c = tuple(x % 12 for x in raw)
                    d = tuple(x+y for x,y in zip(c,w))
                    if (c,d) in kept:
                        candidates.append((c,d,pi,signs,flip,raw))
        assert candidates, (a,b)
        c,d,pi,signs,flip,raw = min(candidates)
        shear = tuple(z // 12 for z in raw)
        mapped = set()
        for point in template(a,b):
            v = tuple(s*point[i] for s,i in zip(signs,pi))
            h = 1-point[3] if flip else point[3]
            mapped.add(v+(h-dot(shear,v),))
        assert mapped == set(template(c,d)), (a,b,c,d)


def simple(points, forms):
    if any(not (min(xs) < 0 < max(xs))
           for f in forms for xs in [[dot(q[:3], f) for q in points]]):
        return 'halfspace'
    for i in range(3):
        total = 0
        for t in (-1,0,1):
            group = [q for q in points if q[i] == t]
            if not group:
                continue
            capacity = (1, 2, 4, 9)[dim(group)]
            costs = Counter(q[:3] for q in group)
            total += min(capacity, sum(min(2, cost) for cost in costs.values()))
        if total < 21:
            return 'layers'
    return None


def forbidden(points):
    """Witness a positive nonintegral relation in a planar quartet."""
    assert len(points) == 4 and dim(points) == 2
    if any(dim(g) == 1 for g in combinations(points, 3)):
        return True
    for i, j in combinations(range(4), 2):
        m = [(1, q[i], q[j]) for q in points]
        coeffs = []
        for k in range(4):
            a, b, c = m[:k]+m[k+1:]
            coeffs.append((-1)**k * dot(a, cross(b,c)))
        if any(coeffs):
            break
    u = primitive(coeffs)
    assert all(u) and sum(u) == 0
    assert all(dot(u, col) == 0 for col in zip(*points))
    ds = sorted({Fraction(j, abs(k)) for k in u for j in range(abs(k)+1)})
    for l, r in zip(ds, ds[1:]):
        vals = [(z*(l+r)/2) % 1 for z in u]
        if min(vals) > 0 and sum(vals) == 1:
            return True
    return False


def four_catalog():
    """All 19 and 20 site masks in the separate four-dimensional census."""
    path = Path(__file__).resolve().parent.parent / "center" / "orbits.json"
    seeds = json.loads(path.read_text(encoding="utf-8"))
    grid = tuple(product((-1, 0, 1), repeat=4))
    bits = {v: 1 << i for i, v in enumerate(grid)}
    orbits = {}
    for n, total in ((19, 3536), (20, 68)):
        masks = set()
        for number in seeds[str(n)]:
            m = int(number, 16)
            support = [p for p in grid if bits[p] & m]
            assert len(support) == n
            for pi in permutations(range(4)):
                for signs in product((-1, 1), repeat=4):
                    masks.add(sum(bits[tuple(s*v[i] for i, s in zip(pi, signs))]
                                  for v in support))
        assert len(masks) == total
        orbits[n] = masks
    return bits, orbits


def has_prism(points):
    """A prism needs three corners and a parallel pair at each edge midpoint."""
    by_sum = {}
    for i, j in combinations(range(len(points)), 2):
        u, v = points[i], points[j]
        key = tuple(x+y for x, y in zip(u, v))
        direction = primitive(sub(u, v))
        # The point order is lexicographic, so all directions have fixed sign.
        by_sum.setdefault(key, {}).setdefault(direction, []).append((i, j))
    for i, j, k in combinations(range(len(points)), 3):
        def pairs(a, b):
            return by_sum[tuple(x+y for x, y in zip(points[a], points[b]))]
        x, y, z = pairs(i, j), pairs(j, k), pairs(i, k)
        for d in x.keys() & y.keys() & z.keys():
            if any(primitive(sub(points[a], points[b])) == d
                   for a, b in ((i, j), (j, k), (i, k))):
                continue  # A unit set cannot have three collinear points.
            for p, q, r in product(x[d], y[d], z[d]):
                if len(set((i, j, k) + p + q + r)) == 9:
                    return True
    return False


def verify_slab(points, cap, shear, center, census):
    bits, orbits = census
    assert len(shear) == 3 and all(type(x) is int for x in shear)
    assert type(center) is int and cap in (18, 19, 20)
    code = 0
    for p in points:
        v = p[:3]
        t = p[3] - dot(shear, v) - center
        assert -1 <= t <= 1
        code |= bits[v + (t,)]
    assert code.bit_count() == len(points)
    if cap < 20:
        assert all(m & code != m for m in orbits[cap+1])


def certificate(points, proof, stats, census):
    catalog, root = proof
    masks = []
    for code, cap, *params in catalog:
        assert type(cap) is int
        mask = int(code, 16)
        assert 0 < mask < (1 << len(points))
        subset = [p for i, p in enumerate(points) if mask >> i & 1]
        if cap in (18, 19, 20):
            verify_slab(subset, cap, *params, census)
            stats[f'slabs {cap}'] += 1
        elif cap == 8:
            assert dim(subset) <= 3 and not has_prism(subset)
            stats['prism exclusions'] += 1
        elif cap == 3:
            assert forbidden(subset)
            stats['quartets'] += 1
        else:
            assert dim(subset) <= {2: 1, 4: 2, 9: 3}[cap]
            stats['flats'] += 1
        masks.append((mask, cap))

    def visit(node, yes, free):
        if node and type(node[0]) is int:
            i, low, high = node
            bit = 1 << i
            assert bit & free
            stats['splits'] += 1
            visit(low, yes, free ^ bit)
            visit(high, yes | bit, free ^ bit)
            return
        stats['leaves'] += 1
        total = SCALE * yes.bit_count()
        credit = [0]*len(points)
        for i, weight in node:
            assert type(weight) is int and weight > 0
            assert type(i) is int and 0 <= i < len(masks)
            mask, cap = masks[i]
            remaining = cap - (mask & yes).bit_count()
            if remaining < 0:
                return
            total += weight * remaining
            live = mask & free
            while live:
                bit = live & -live
                credit[bit.bit_length()-1] += weight
                live ^= bit
        total += sum(max(0, SCALE-x) for i, x in enumerate(credit) if free >> i & 1)
        assert total < 21*SCALE

    visit(root, 0, (1 << len(points))-1)


def main():
    forms = normals()
    census = four_catalog()
    records = json.loads(Path(__file__).with_name('twenty_covers.json').read_text(encoding='utf-8'))
    stats = Counter()
    entries = list(charts())
    reps = [(a,b) for a,b in entries if canonical(a,b)]
    assert (len(entries), len(reps)) == (2473, 1213)
    check_reductions(entries, reps)
    print('Raw charts', len(entries), 'representatives', len(reps))
    for i, (a,b) in enumerate(reps):
        p = template(a,b)
        if str(i) in records:
            stats['covers'] += 1
            certificate(p, records.pop(str(i)), stats, census)
        else:
            reason = simple(p, forms)
            assert reason, (i,a,b)
            stats[reason] += 1
    assert not records
    assert stats["covers"] == 398 and stats["leaves"] == 7000
    for k, v in sorted(stats.items()):
        print(k, v)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O for exact checks')
    main()
