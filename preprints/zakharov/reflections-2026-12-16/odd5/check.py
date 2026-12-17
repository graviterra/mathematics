"""Exhaustive enumeration of even-support signed links in dimension four."""

import os
import subprocess
from functools import cache, reduce
from itertools import combinations, islice, permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

ROOTS = [v for v in product((-1, 0, 1), repeat=4) if sum(map(abs, v)) == 2]
CORNERS = list(product((-1, 1), repeat=4))
P = ROOTS + CORNERS
A = np.array(P, dtype="int64")
SINGLE = 1 << 40
DIRECTIONS = tuple(i for i in range(40) if P[i] < tuple(-u for u in P[i]))


def mask(v):
    return sum(1 << i for i in v)


def subsets(a):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a -= b


def det(a):
    if not a:
        return 1
    return sum(
        v * (-1) ** i * det([b[:i] + b[i + 1 :] for b in a[1:]])
        for i, v in enumerate(a[0])
    )


@cache
def separators(r, ax):
    if r == 0:
        return []
    vv = sorted({tuple(P[i][j] for j in ax) for i in DIRECTIONS})
    forms = set()
    for rows in combinations(vv, r - 1):
        h = tuple((-1) ** k * det([b[:k] + b[k + 1 :] for b in rows]) for k in range(r))
        if any(h):
            d = A[:, ax] @ np.array(h)
            forms.add(
                (
                    mask(np.nonzero(d > 0)[0].tolist()),
                    mask(np.nonzero(d < 0)[0].tolist()),
                )
            )
    return list(forms)


def mod_masks():
    out = set()
    for q, p in ((32, 2), (9, 3), (5, 5), (7, 7)):
        target = q // p
        for s in range(0, q**4, 4096):
            a = np.arange(s, min(s + 4096, q**4))
            B = np.stack([a // q**i % q for i in range(4)], axis=1)
            v = ((B @ A.T) % q == target) @ (1 << np.arange(40))
            out.update(np.unique(v).tolist())
        print("Character denominator", q, "total masks", len(out), flush=True)
    return out


def maximal(a):
    if not a:
        return set()
    groups = [0] * 41
    out = []
    for x in sorted(a, key=int.bit_count, reverse=True):
        test = -1
        for i in subsets(x):
            test &= groups[i]
            if not test:
                break
        if test:
            continue
        for i in subsets(x):
            groups[i] |= 1 << len(out)
        out.append(x)
    return set(out)


def generate():
    mod = mod_masks()

    @cache
    def links(t, r):
        if r == 0:
            return frozenset({SINGLE})
        vs = list(subsets(t))
        ax = next(
            c
            for c in combinations(range(4), r)
            if any(det([[P[i][j] for j in c] for i in q]) for q in combinations(vs, r))
        )
        a = {t & w for w in mod}
        choices = set()
        for left, right in separators(r, ax):
            both = t & ~(left | right)
            if (left & t) == 0:
                continue
            if both.bit_count() < 2 * (r - 1):
                continue
            if not any(
                det([[P[i][j] for j in c] for i in q])
                for q in combinations(list(subsets(both)), r - 1)
                for c in combinations(ax, r - 1)
            ):
                continue
            choices.add((left & t, right & t))
            choices.add((right & t, left & t))
        for left, right in choices:
            a.update(left | w for w in links(t & ~(left | right), r - 1))
        b = maximal(a)

        return frozenset(b)

    ans = links(SINGLE - 1, 4)
    return sorted(ans)


def simplex_limits(pts, r):
    n = len(pts)
    M = np.array(pts, dtype="int64")
    det = np.zeros([n] * r, dtype=np.int64)
    for order in permutations(range(r)):
        sign = (-1) ** sum(1 for i, j in combinations(order, 2) if i > j)
        det += sign * reduce(np.multiply, np.ix_(*(M[:, j] for j in order)))
    it = combinations(range(n), r + 1)
    seen = set()
    while chunk := list(islice(it, 20000)):
        b = np.array(chunk)
        s = np.stack(
            [det[tuple(np.delete(b, k, axis=1).T)] * (-1) ** k for k in range(r + 1)]
        )
        d = abs(s.sum(axis=0))
        g = np.gcd.reduce(s)
        ix = d != 0
        seen.update(map(tuple, np.unique(np.array([d[ix], g[ix]]).T, axis=0).tolist()))
    return seen


def check_moduli():
    for r in range(1, 5):
        projected = sorted(
            {v[:r] for v in product((-1, 0, 1), repeat=4) if sum(v) % 2 == 0 and any(v)}
            - {(0,) * r}
        )
        pairs = simplex_limits(projected, r)
        qs = set()
        for d, g in pairs:
            assert d % g == 0
            for p in range(2, d + 1):
                if d // g % p == 0 and all(p % i for i in range(2, p)):
                    q = p
                    while d % (p * q) == 0:
                        q *= p
                    qs.add(q)
        print("Rank", r, "required prime powers", sorted(qs))
        assert all(any(Q % q == 0 for Q in (32, 9, 5, 7)) for q in qs)


BITC = np.array([i.bit_count() for i in range(65536)], dtype="int32")


def pop(a):
    return BITC[a & 65535] + BITC[a >> 16]


def forbids():
    v = np.arange(65536)
    bits = np.zeros(65536, dtype="int32")
    for i, j in combinations(range(16), 2):
        y = tuple((a + b) // 2 for a, b in zip(CORNERS[i], CORNERS[j]))
        if y in ROOTS:
            bits |= ((v >> i) & (v >> j) & 1) << ROOTS.index(y)
    return bits


def roots(m):
    return m & ((1 << 24) - 1)


def corner(m):
    return (m >> 24) & 65535


def upper(masks):
    corner_codes = corner(masks)
    root_codes = roots(masks)
    bonus = ((masks >> 40) * 3).astype("int16")
    upper = np.full(65536, -1, dtype="int16")
    forbid = forbids()
    for c in range(0, 65536, 1024):
        inp = np.arange(c, c + 1024)[:, None]
        i, j = np.nonzero((inp & corner_codes) == inp)
        w = pop(root_codes[j] & ~forbid[i + c]) + bonus[j]
        np.maximum.at(upper[c : c + 1024], i, w.astype("int16"))
    return upper


def pack(a, indices):
    return sum(((a >> i) & 1) << j for j, i in enumerate(indices))


def unpack(a, indices):
    return sum(((a >> j) & 1) << i for j, i in enumerate(indices))


@cache
def orbits():
    acts = [
        [CORNERS.index(tuple(x[i] * t for i, t in zip(perm, s))) for x in CORNERS]
        for perm in permutations(range(4))
        for s in CORNERS
    ]
    ids = np.full(65536, -1, dtype="int32")
    for i in range(65536):
        if ids[i] == -1:
            vals = [unpack(i, a) for a in acts]
            ids[vals] = i
    return ids


def links():
    signs = [(i, s) for i in range(4) for s in (-1, 1)]
    return np.stack(
        [
            pack(np.arange(65536), [j for j, x in enumerate(CORNERS) if x[i] == s])
            for i, s in signs
        ],
        axis=-1,
    )


def trials(up):
    orb = orbits()
    side = links()
    allowed = up >= 0
    for a in np.flatnonzero(allowed & (orb == np.arange(65536))):
        choices = np.flatnonzero(allowed & (orb >= a))
        codes = side[a] + 256 * side[choices]
        viable = (orb[codes].min(axis=1) >= a) & allowed[codes].all(axis=1)
        choices = choices[viable]
        codes = codes[viable]
        k = BITC[a] + BITC[choices]
        slack = up[a] + up[choices] + up[codes].sum(axis=1) + 3 * k - 129
        yield a, choices, codes, slack, k


def allrows(li):
    forb = forbids()
    rows = []
    index = [0]
    for c in range(65536):
        v = li[(corner(li) & c) == c]
        w = {int(t) for t in (roots(v) & ~forb[c]) | ((v & SINGLE) >> 16)}
        rows.extend(sorted(maximal(w) or {0}, key=int.bit_count, reverse=True))
        index.append(len(rows))
    return np.array(index, dtype="int32"), np.array(rows, dtype="int32")


def placement():
    signs = [(i, s) for i in range(5) for s in (-1, 1)]
    triples = [x for x in product((-1, 0, 1), repeat=5) if sum(map(abs, x)) == 3]
    msets = []
    for q, (i, s) in enumerate(signs):
        msets.append([triples.index(y[:i] + (s,) + y[i:]) for y in ROOTS] + [80 + q])
    return np.array(msets, dtype=np.int32)


def codes():
    corners = list(product((-1, 1), repeat=4))
    codes = []
    base = np.arange(65536, dtype="uint16")
    for p in permutations(range(4)):
        for s in corners:
            dst = [
                corners.index(tuple(x[i] * k for i, k in zip(p, s))) for x in corners
            ]
            codes.append(sum(((base >> i) & 1) << v for i, v in enumerate(dst)))
    return np.array(codes)


def run(a):
    m = codes()
    orbit = m.min(axis=0)
    which = np.argsort(m, axis=0).astype("uint16")
    minfreq = (m == orbit).sum(axis=0)

    def side(x, y):
        z = orbit[x] == rows[:, 0]
        result = np.full(len(x), 65536, dtype="uint32")
        if not z.any():
            return result
        for n in np.unique(minfreq[x[z]]):
            ix = z & (minfreq[x] == n)
            result[ix] = m[which[:n, x[ix]], y[ix]].min(axis=0)
        return result

    for k in range(7, 21):
        rows = a[a[:, 10] == k].copy()
        assert (orbit[rows[:, :10]] >= rows[:, 0, None]).all()
        for i in range(10):
            best = side(rows[:, i], rows[:, i ^ 1])
            rows = rows[rows[:, 1] <= best]

        yield rows


def data_low(first_rows):
    tri = [x for x in product((-1, 0, 1), repeat=5) if sum(map(abs, x)) == 3]
    roots = [x[1:] for x in tri if x[0] == -1]
    c = np.array(
        [
            sum((1 << i) for i, x in enumerate(roots) if x[j] == s)
            for j in range(4)
            for s in [-1, 1]
        ],
        dtype="uint32",
    )
    non = np.array(
        [
            sum(
                (1 << i)
                for i, x in enumerate([y for y in tri if y[0] == 0])
                if x[j + 1] == s
            )
            for j in range(4)
            for s in [-1, 1]
        ],
        dtype="uint32",
    )
    bonus = np.zeros(1 << 24, dtype=np.int8) - 32
    for x in first_rows:
        x = int(x)
        v = x & 0xFFFFFF
        bonus[v] = max(int(bonus[v]), 3 * (x >> 24))
    for i in range(24):
        a = bonus.reshape(-1, 2, 1 << i)
        np.maximum(a[:, 0], a[:, 1], out=a[:, 0])
    p = np.array([i.bit_count() for i in range(4096)], dtype="int8")
    bonus += (p[:, None] + p).flatten()
    assert bonus.max() == 16
    eq = np.array(
        [
            [roots.index(tuple(x[j] * k for j, k in zip(order, s))) for x in roots]
            for s in product((-1, 1), repeat=4)
            for order in permutations(range(4))
        ]
    )
    seen = set()
    reps = []
    for x in np.flatnonzero(bonus >= 12):
        x = int(x)
        if x in seen:
            continue
        reps.append(x)
        seen.update(
            map(int, np.sum((1 << eq)[:, [i for i in range(24) if x >> i & 1]], axis=1))
        )
    assert len(reps) == 294
    return c, non, bonus, np.array(reps, dtype="int32")


def verify_small(path, li):
    roots = [x for x in product((-1, 0, 1), repeat=4) if sum(map(abs, x)) == 2]
    sg = [(j, s) for j in range(5) for s in [-1, 1]]
    corner = list(product((-1, 1), repeat=5))
    mid = [x for x in product((-1, 0, 1), repeat=4) if sum(map(abs, x)) == 3]
    ids = [
        [corner.index(x[:i] + (s,) + x[i:]) for x in product((-1, 1), repeat=4)]
        for i, s in sg
    ]

    def expand(msk, indices):
        return sum(1 << v for i, v in enumerate(indices) if msk >> i & 1)

    def compress(msk, indices):
        return sum(1 << i for i, v in enumerate(indices) if msk >> v & 1)

    @cache
    def possible(r):
        return [(x >> 24) for x in li if r & x == r]

    @cache
    def allowed(r):
        u = 0
        for x in possible(r):
            u |= x
        return u & 65535

    @cache
    def conflicts(r):
        b = set()
        for i, x in enumerate(corner[:16]):
            for j, y in enumerate(corner[:i]):
                a = tuple((u + v) // 2 for u, v in zip(x[1:], y[1:]))
                if a in roots and r >> roots.index(a) & 1:
                    b.add(1 << i | 1 << j)
        return b

    @cache
    def value(r, c):
        if any(w & c == w for w in conflicts(r)):
            return -1
        return max((x >> 16 for x in possible(r) if x & c == c), default=-1)

    R = [sum(1 << j for j, v in enumerate(roots) if v[i] == s) for i, s in sg[:-2]]
    Ri = [[j for j in range(24) if m >> j & 1] for m in R]
    Mi = [[j for j, v in enumerate(mid) if v[i] == s] for i, s in sg[:-2]]

    def finish(a, b, m):
        links = [a, b] + [
            compress(a, r) + (compress(b, r) << 18) + (compress(m, v) << 6)
            for r, v in zip(Ri, Mi)
        ]
        assert sum(x.bit_count() for x in links) == 3 * (
            a.bit_count() + b.bit_count() + m.bit_count()
        )
        live = 2**32 - 1
        for j, r in enumerate(links):
            live &= ((2**32 - 1) ^ expand(65535, ids[j])) | expand(allowed(r), ids[j])
        y = sum(value(r, 0) for r in links)
        base = a.bit_count() + b.bit_count() + m.bit_count()
        return links, live, base, y

    total = 0
    rows = []
    with path.open() as f:
        for line in f:
            total += 1
            a, b, m = map(int, line.split())
            links, live, base, y = finish(a, b, m)
            assert y >= 0 and base + y >= 37
            if base + y + live.bit_count() >= 43:
                rows.append((a, b, m, links, live, base, y))
    assert total == 110759 and len(rows) == 6878
    tested = 0
    for a, b, m, links, live, base, y in rows:
        cand = [i for i in range(32) if live >> i & 1]
        for k in range(max(0, 43 - base - y), min(len(cand), 6) + 1):
            for chosen in combinations(cand, k):
                c = sum(1 << i for i in chosen)
                tested += 1
                vals = [value(r, compress(c, v)) for r, v in zip(links, ids)]
                assert min(vals) < 0 or base + k + sum(vals) < 43, (a, b, m, chosen)
    print(
        "At most six corners:",
        len(rows),
        "rows needing",
        tested,
        "subset tests",
        flush=True,
    )


def edel():
    z = [-1, -1, 0, 1, 1, 0, -1, 0, 0, -1, 1, 0, 0, 1]
    u = [-1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1]
    v = [0, -1, -1, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1]
    a = {
        (x, int(x == 0) - int(i >= 6), z[i], u[i], v[i])
        for x in (-1, 0, 1)
        for i in range(14)
    }
    corner = list(product((-1, 1), repeat=5))
    trip = [p for p in product((-1, 0, 1), repeat=5) if sum(map(abs, p)) == 3]
    single = [(0,) * j + (s,) + (0,) * (4 - j) for j in range(5) for s in (-1, 1)]
    masks = [
        mask(i for i, p in enumerate(CORNERS) if p[:j] + (s,) + p[j:] in a)
        for j in range(5)
        for s in (-1, 1)
    ]
    non = mask(i for i, p in enumerate(trip + single) if p in a)
    count = len(a.intersection(corner))
    assert count + non.bit_count() == len(a) == 42
    return np.array(masks + [count], dtype=np.int32), np.array(
        [(non >> (32 * i)) & 0xFFFFFFFF for i in range(3)], dtype=np.uint32
    )


def worker(d, name, arrays, *args):
    exe = Path(d) / name
    subprocess.run(
        [
            os.environ.get("CC", "gcc"),
            "-std=c11",
            "-march=native",
            "-O3",
            "-Wall",
            "-Wextra",
            str(Path(__file__).with_name(name + ".c")),
            "-o",
            str(exe),
        ],
        check=True,
    )
    data = Path(d) / "data"
    with data.open("wb") as f:
        for a in arrays:
            a.tofile(f)
    subprocess.run([str(exe), str(data), *args], check=True)


def main():
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    check_moduli()
    li = np.array(generate(), dtype=np.int64)
    assert len(li) == 4795
    upper_bound = upper(li)
    print("Maximal local masks", len(li))
    a = np.vstack(
        [
            np.column_stack((np.full(len(b), i), b, codes, k))[slack >= 0]
            for i, b, codes, slack, k in trials(upper_bound)
        ]
    ).astype(np.int32)
    assert len(a) == 1155367
    print("Masks before residual symmetry", len(a))
    assert max(a[:, 10]) == 20
    q = np.vstack(list(run(a)))
    assert len(q) == 347250
    print("Surviving orbits with at least seven corners", len(q), flush=True)
    ix, rows = allrows(li)
    print("Candidate rows over all local corner masks", len(rows), flush=True)
    assert len(rows) == 1030378
    pos = placement()
    assert pos.shape == (10, 25)
    assert np.bincount(pos.flatten()).tolist() == [3] * 80 + [1] * 10
    with TemporaryDirectory() as d:
        out = Path(d) / "triples.txt"
        worker(d, "triples", data_low(rows[: ix[1]]), out)
        verify_small(out, li.tolist())
        worker(d, "intersection", (pos, ix, rows, *edel(), q))
    print("No unit subset of 43 labels among the 122 odd ternary points")


if __name__ == "__main__":
    main()
