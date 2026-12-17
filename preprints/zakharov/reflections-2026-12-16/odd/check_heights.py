"""Exact obstruction for a supplied stream of odd four-cube lift masks.

Run with Python 3.10+ in the same directory as check_doubles and cycle_bounds.
All eliminations are over the integers. A surviving branch raises an error.
"""

import sys
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from pathlib import Path

from check_doubles import LINKS, TRIPLES
from cycle_bounds import CYCLES, EDGES, bits, compatible, lengths_in

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

C = [tuple(i for i in range(12) if c >> i & 1) for c in CYCLES]


def noncyc(M):
    """Return the mask of edges which lie on no active cycle."""
    l = [c for c in CYCLES if c & M == c]
    z = M
    for c in l:
        z &= ~c
    return z


def masks(m, a, i):
    l = LINKS[i]
    d = sum(1 << k for k, v in enumerate(l[:12]) if m >> v & 1)
    g = sum(1 << k for k, v in enumerate(l[:12]) if (m | a) >> v & 1)
    q = 2 if m >> l[12] & 1 else 1 if a >> l[12] & 1 else 0
    return g, d, q


def mask(c):
    return sum(1 << k for k in c)


@lru_cache(None)
def order(a):
    """Find a forest to gauge to zero, then determine edges by cycle sums."""
    cycles = [c for c in C if mask(c) & a == mask(c)]
    active = [i for i in range(12) if a >> i & 1]
    for r in range(3, -1, -1):
        for tree in combinations(active, r):
            unknown = set(active) - set(tree)
            steps = []
            while unknown:
                cs = [c for c in cycles if len(unknown.intersection(c)) == 1]
                if not cs:
                    break
                c = cs[0]
                (j,) = unknown.intersection(c)
                unknown.remove(j)
                now = [w for w in cycles if j in w and not unknown.intersection(w)]
                steps.append((j, c, now))
            if not unknown and not any(set(c) <= set(tree) for c in cycles):
                # Underlying edges in tree must be independent.
                labels = list(range(4))
                ok = True
                for j in tree:
                    v, w = EDGES[j]
                    x, y = labels[v], labels[w]
                    if x == y:
                        ok = False
                        break
                    labels = [x if b == y else b for b in labels]
                if ok:
                    return steps, cycles
    raise RuntimeError((a, cycles))


@lru_cache(None)
def normalizations(a, d, q):
    """All feasible normalized lower heights and gaps, up to potentials."""
    steps, cycles = order(a)
    h = [0] * 12
    for i in range(12):
        if a >> i & 1 == 0:
            h[i] = None
    out = []
    gaps = tuple(j for j in range(12) if d >> j & 1)
    for g in product(
        *(range(1, 1 + min(len(c) for c in cycles if j in c) - q) for j in gaps)
    ):
        g0 = [0] * 12
        for x, y in zip(gaps, g):
            g0[x] = y
        ub = {c: len(c) - (q == 2) - sum(g0[j] for j in c) for c in cycles}
        lb = int(q > 0)
        if min(ub.values(), default=1) < lb:
            continue

        def run(i, bot, top, g0=g0, ub=ub, lb=lb):
            if i == len(steps):
                out.append((tuple(h), tuple(g0)))
                if q == 1:
                    out.append(
                        (
                            tuple(
                                -x - y if x is not None else None for x, y in zip(h, g0)
                            ),
                            tuple(g0),
                        )
                    )
                return
            j, c, now = steps[i]
            val = sum(h[v] for v in c if v != j)
            for t in range(lb, ub[c] + 1):
                h[j] = t - val
                low = bot
                high = top
                for k in now:
                    z = sum(h[v] for v in k)
                    if z < lb or z > ub[k]:
                        break
                    if not z:
                        low |= 1 if len(k) == 3 else 2
                    if q != 2 and z == ub[k]:
                        high |= 1 if len(k) == 3 else 2
                    if low == 3 or high == 3:
                        break
                else:
                    run(i + 1, low, high)

        run(0, 0, 0)
    return out


def data(m, u):
    out = []
    for i in range(8):
        a, d, q = masks(m, u, i)
        a ^= noncyc(a)
        d &= a
        if q == 0 and compatible(lengths_in(a)):
            a = d = 0
        out.append((a, d, q))
    return out


def eliminate(r, u, y):
    """Cancel column y from row r by row u, then divide by a positive gcd."""
    a, b = r[y], u[y]
    z = {k: b * r.get(k, 0) - a * u.get(k, 0) for k in r.keys() | u.keys()}
    g = gcd(*z.values())
    return {k: v // g for k, v in z.items() if v}


@lru_cache(2048)
def options(i, param):
    a, d, q = param
    l = LINKS[i]
    return [
        {
            **{l[k]: v for k, v in enumerate(h) if v is not None},
            **{32 + l[k]: v for k, v in enumerate(g) if v},
        }
        for h, g in normalizations(a, d, q)
    ]


@lru_cache(512)
def left(masks):
    """Eliminate shared heights and the local affine gauges, retaining formal right sides."""
    basis = {}
    rows = []
    for i, a in enumerate(masks):
        for bit in bits(a):
            x = LINKS[i][bit.bit_length() - 1]
            r = {x: 1, 32 + 5 * i: 1}
            for j in range(4):
                if i // 2 != j and TRIPLES[x][j]:
                    r[33 + 5 * i + j] = TRIPLES[x][j]
            r[72 + 32 * i + x] = 1
            while r:
                y = min(r)
                if y >= 72:
                    rows.append(tuple((*divmod(k - 72, 32), v) for k, v in r.items()))
                    break
                if y not in basis:
                    basis[y] = r
                    break
                r = eliminate(r, basis[y], y)
    return tuple(rows)


@lru_cache(None)
def ids(i, a):
    return {LINKS[i][k] for k in range(12) if a >> k & 1}


@lru_cache(4096)
def keys(i, j, param, a):
    """Necessary signatures of a shared square contrast and any shared gaps."""
    M = ids(i, param[0]) & ids(j, a)
    if not M:
        return [()] * len(options(i, param))
    k = next(n for n in range(4) if n != i // 2 and n != j // 2)

    def sig(h):
        z = sum(h[x] * (1 if TRIPLES[x][k] else -1) for x in M) if len(M) == 4 else 0
        u = (z,) + tuple(h.get(x + 32, 0) for x in sorted(M))
        g = gcd(*u)
        return tuple(v // g for v in u) if g else u

    return [sig(h) for h in options(i, param)]


def possible(h, relations):
    """Reject only upon a one-sign linear equation in the positive scales."""
    basis = {}
    for cv in relations:
        d = [0] * 8
        for i, x, c in cv:
            d[i] += c * h[i][x]
        r = {k: v for k, v in enumerate(d) if v}
        while r:
            if min(r.values()) > 0 or max(r.values()) < 0:
                return False
            y = min(r)
            if y not in basis:
                basis[y] = r
                break
            r = eliminate(r, basis[y], y)
    for y in sorted(basis, reverse=True):
        for j, r in basis.items():
            if y > j and y in r:
                nxt = eliminate(r, basis[y], y)
                if min(nxt.values()) > 0 or max(nxt.values()) < 0:
                    return False
                basis[j] = nxt
    return True


def check(m, u, collect=None):
    """True means that the obstruction has failed on at least one branch."""
    param = data(m, u)
    op = [options(i, p) for i, p in enumerate(param)]
    code = {
        (i, j): keys(i, j, param[i], param[j][0])
        for i in range(8)
        for j in range(8)
        if i != j
    }
    gaps = []
    for x in range(32):
        ix = [i for i in range(8) if op[i] and 32 + x in op[i][0]]
        for i in ix[1:]:
            gaps.append(((ix[0], 32 + x, 1), (i, 32 + x, -1)))
    rows = None
    h = [None] * 8

    def walk(opts):
        nonlocal rows
        if not opts:
            if rows is None:
                rows = tuple(gaps) + left(tuple(p[0] for p in param))
            live = possible(h, rows)
            if live and collect is not None:
                collect.append(h.copy())
                return False
            return live
        i = min(opts, key=lambda x: len(opts[x]))
        choices = opts.pop(i)
        for ix in choices:
            state = {}
            for j, ls in opts.items():
                k = code[i, j][ix]
                d = code[j, i]
                state[j] = [b for b in ls if d[b] == k]
                if not state[j]:
                    break
            else:
                h[i] = op[i][ix]
                if walk(state):
                    return True
        return False

    return walk({i: range(len(o)) for i, o in enumerate(op)})


def audit(path):
    count = 0
    with path.open() as source:
        for line in source:
            first, second, *_ = line.split()
            doubles, singles = int(first, 16), int(second, 16)
            assert 0 <= doubles < 2**40 and 0 <= singles < 2**40
            assert not doubles & singles
            assert 2 * doubles.bit_count() + singles.bit_count() == 43
            if check(doubles, singles):
                raise AssertionError(f"Unresolved branch at {first} {second}")
            count += 1
    print(path.name, "masks", count, "unresolved 0", flush=True)
    return count


if __name__ == "__main__":
    if not sys.argv[1:]:
        raise SystemExit("Pass one or more mask files")
    count = sum(audit(Path(name)) for name in sys.argv[1:])
    assert count > 0
    print("Total masks", count, "unresolved 0")
