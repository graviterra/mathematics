"""Exact doubled-square obstruction. Run with Python 3.10+ and assertions."""
from collections import Counter
from itertools import combinations, permutations, product

from cube import canonical, partitions


def first_layers(n):
    """Pairs of coordinate partitions of A up to simultaneous relabeling."""
    columns = [c for c in partitions(n) if max(Counter(c).values()) <= 4]
    index = {c: i for i, c in enumerate(columns)}
    actions = [tuple(index[canonical(c[p] for p in perm)] for c in columns)
               for perm in permutations(range(n))]
    for i, x in enumerate(columns):
        if any(f[i] < i for f in actions):
            continue
        for j, y in enumerate(columns[i:], i):
            if max(Counter(zip(x, y)).values()) > 2:
                continue
            if any(tuple(sorted((f[i], f[j]))) < (i, j) for f in actions):
                continue
            yield list(zip(x, y))


def noncentral(p, q):
    return p[0] != q[0] and p[1] != q[1]


def opposite_layers(a):
    """Encode B' coordinates missing from A by -1, then refine these labels."""
    n = len(a)
    signatures = []
    neighbors = {}
    caps = {}
    for b in product(*(sorted(set(c) | {-1}) for c in zip(*a))):
        f = [i for i in range(n) if noncentral(a[i], b)]
        if len({a[i] for i in f}) < len(f):
            continue
        if any(max(Counter(c).values()) > 2 for c in zip(*(a[i] for i in f))):
            continue
        signatures.append(b)
        neighbors[b] = set(f)
        # Each dictionary key names the event counted, and the value its cap.
        bound = {}
        if -1 not in b:
            bound["pair", b] = 1 if f else 2
        for d, v in enumerate(b):
            if v >= 0:
                bound["level", d, v] = 4
                for i in f:
                    bound["neighbor", d, v, i] = 2
        for i, j in combinations(f, 2):
            equal = any(u == v for u, v in zip(a[i], a[j]))
            bound["common", i, j] = 2 if equal else 4
        caps[b] = bound

    def compatible(b, c):
        common = neighbors[b] & neighbors[c]
        if len(common) > 4:
            return False
        for d in range(2):
            levels = {a[i][d] for i in common}
            if len(common) > 2 and len(levels) < len(common):
                return False
            if b[d] == c[d] != -1 and len(levels) > 1:
                return False
        return True

    adj = {b: {c for c in signatures if compatible(b, c)} for b in signatures}
    counts = Counter()

    def visit(prefix, options):
        if len(prefix) == 13-n:
            yield prefix
            return
        for i, b in enumerate(options):
            if any(counts[key] >= cap for key, cap in caps[b].items()):
                continue
            counts.update(caps[b].keys())
            yield from visit(prefix + [b], [c for c in options[i:] if c in adj[b]])
            counts.subtract(caps[b].keys())

    yield from visit([], signatures)


def refinements(a, pattern):
    def choices(col, start):
        for extra in partitions(col.count(-1)):
            labels = iter(extra)
            yield tuple(v if v >= 0 else start+next(labels) for v in col)

    for x, y in product(*(choices(c, max(t)+1) for c, t in zip(zip(*pattern), zip(*a)))):
        if max(Counter(x).values()) > 4 or max(Counter(y).values()) > 4:
            continue
        b = list(zip(x, y))
        if any(k > 2 or k > 1 and any(noncentral(u, v) for u in a)
               for v, k in Counter(b).items()):
            continue
        yield b


def paths(values, edges):
    """The graph of required unit differences must be a union of paths."""
    g = {v: set() for v in values}
    for u, v in edges:
        g[u].add(v)
        g[v].add(u)
    if any(len(t) > 2 for t in g.values()):
        return None
    seen = set()
    components = []
    for u in sorted(g):
        if len(g[u]) > 1 or u in seen:
            continue
        path = []
        while True:
            path.append(u)
            seen.add(u)
            if not (g[u] - seen):
                break
            u, = g[u] - seen
        components.append(path)
    if len(seen) != len(g):
        return None
    return sorted(components, key=len, reverse=True)


def covers(a, b):
    """Select at least one adjacent pair per noncentral comparison."""
    levels = [set(c) for c in zip(*(a+b))]
    available = set()
    for d, (x, y) in enumerate(zip(zip(*a), zip(*b))):
        left = Counter(x)
        right = Counter(y)
        for u, v in combinations(sorted(levels[d]), 2):
            if all(left[i]+right[j] <= 4 or {left[i], right[j]} == {1, 4}
                   for i, j in ((u, v), (v, u))):
                available.add((d, u, v))
    needs = []
    for p, q in product(a, b):
        if noncentral(p, q):
            pair = {(d, min(u, v), max(u, v)) for d, (u, v) in enumerate(zip(p, q))}
            if not pair & available:
                return
            needs.append(pair & available)

    def visit(chosen, banned):
        components = [paths(lev, [(i, j) for k, i, j in chosen if k == d])
                      for d, lev in enumerate(levels)]
        if None in components:
            return
        todo = [t-banned for t in needs if not t & chosen]
        if not todo:
            yield components
            return
        for edge in sorted(min(todo, key=len)):
            yield from visit(chosen | {edge}, banned)
            banned = banned | {edge}
    yield from visit(set(), set())


def positions(components, start):
    """A position is a component variable plus a signed integer offset."""
    signs = [(1,) if i == 0 or len(c) == 1 else (-1, 1)
             for i, c in enumerate(components)]
    for direction in product(*signs):
        yield {v: (i+start, j*direction[i])
               for i, c in enumerate(components) for j, v in enumerate(c)}


def consistent(a, b, x, y):
    """Rational consistency of bilinear heights via integer elimination."""
    # Variables are component offsets, then one height per label, then a constant.
    start = max(i for i, _ in y.values()) + 1
    last = start + len(a) + len(b)
    pivots = {}

    def reduce_row(h):
        for k, row in pivots.items():
            if h[k]:
                h = [row[k]*u - h[k]*v for u, v in zip(h, row)]
        return h

    for i, p in enumerate(a):
        for j, q in enumerate(b):
            if not noncentral(p, q):
                continue
            u, r = x[p[0]]
            v, s = x[q[0]]
            w, t = y[p[1]]
            z, f = y[q[1]]
            assert u == v or w == z
            h = [0]*(last+1)
            h[u] += t-f
            h[v] -= t-f
            h[w] += r-s
            h[z] -= r-s
            h[-1] = (r-s)*(t-f)
            h[start+i] = h[start+len(a)+j] = -1
            row = reduce_row(h)
            if any(row):
                k = next(idx for idx, value in enumerate(row) if value)
                if k == last:
                    return False
                pivots[k] = row
    for col in (x, y):
        for (u, r), (v, s) in combinations(col.values(), 2):
            h = [0]*(last+1)
            h[u] += 1
            h[v] -= 1
            h[-1] = r-s
            if not any(reduce_row(h)):
                return False
    return True


def corner_test(a, b, cx, cy):
    """Both axes split into a 3-block and a 2-block. Test all block orders."""
    assert set(a) == {(0, 0), (0, 1), (1, 0), (1, 1), (2, 2)}
    assert set(b) == {(0, 2), (0, 3), (1, 2), (1, 4),
                      (2, 0), (2, 1), (3, 0), (4, 1)}
    for components in (cx, cy):
        edges = {tuple(sorted(e)) for c in components for e in zip(c, c[1:])}
        assert {(0, 1), (2, 3), (2, 4)} <= edges
    options = [(-1, -2, 1, 0, 2), (4, 3, 1, 0, 2),
               (-2, -1, 1, 0, 2), (3, 4, 1, 0, 2)]
    for x, y in product(options, repeat=2):
        # Equality at a boundary must use a within-block difference.
        sums = [(1+x[i]-x[j], 1+y[u]-y[v], (i < 2) == (j < 2), (u < 2) == (v < 2))
                for (i, u), (j, v) in product(a, b)]
        def forbidden(p, q):
            return (any(t and w == q and (r-p)*(p-1) >= 2 for r, w, s, t in sums)
                    and any(s and r == p and (w-q)*(q-1) >= 2 for r, w, s, t in sums))
        if not any(forbidden(p, q) for p, q in product((0, 2), repeat=2)):
            return False
    return True


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in (4, 5, 6):
        count = [0]*6
        survivors = 0
        for a in first_layers(n):
            count[0] += 1
            for pattern in opposite_layers(a):
                count[1] += 1
                for b in refinements(a, pattern):
                    count[2] += 1
                    for cx, cy in covers(a, b):
                        count[3] += 1
                        for x, y in product(positions(cx, 0), positions(cy, len(cx))):
                            count[4] += 1
                            if consistent(a, b, x, y):
                                count[5] += 1
                                if not corner_test(a, b, cx, cy):
                                    survivors += 1
        print(n, 13-n, *count, "survivors", survivors, flush=True)
        assert survivors == 0


if __name__ == "__main__":
    main()
