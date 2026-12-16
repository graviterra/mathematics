"""Propose the 25 spatial band certificates for Lean to check."""

import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path

import charts
from charts import cross, diff, dot
from GeoTinyMask import GRID, det, shape

T = [(0, 0), (1, 0), (0, 1)]


def bary(p):
    x, y = p
    return (1 - x - y, x, y)


def case(k):
    s = k - 1 if k < 4 else 2
    a, b, c = ((1, 1), (1, 2), (2, 1)) if k < 4 else ((1, 2), (1, 3), (2, 1))
    D = det(a, b, c)
    return sorted((det(a, p, c) // D, det(a, b, p) // D) for p in GRID if shape(s, *p))


def chunks(m):
    while m:
        p = m & -m
        yield p.bit_length() - 1
        m -= p


def layouts():
    return [
        (case(0), []),
        ([p for p in case(1) if p != (0, -2)], [(-1, 0)]),
        (case(1), [(-1, 0), (0, -1)]),
        (case(2), [(0, -1)]),
        (case(3), [(0, -1), (2, 0)]),
    ]


def bins(k, base=4):
    S, _ = layouts()[k]
    F = [(*p, z) for p in S for z in range(-base, base + 2)]
    return F


def factors(w, p, q, r):
    # p has positive weight. other two can be zero.
    if w[:2] == p[:2]:
        return (1, 0, 0)
    d = det(p, q, r)
    if d:
        a, b, c = det(w, q, r), det(p, w, r), det(p, q, w)
        if a * d > 0 and b * d >= 0 and c * d >= 0:
            return (abs(a), abs(b), abs(c))
    else:
        for i, x in enumerate((q, r)):
            if det(p, x, w):
                continue
            for j in range(2):
                if (w[j] - p[j]) * (w[j] - x[j]) < 0:
                    return (
                        abs(w[j] - x[j]),
                        abs(w[j] - p[j]) if not i else 0,
                        abs(w[j] - p[j]) if i else 0,
                    )


def test(W, ps, base):
    n = len(ps)
    R = [()] if n == 3 else [[r] for r in W] if n == 2 else list(combinations(W, 2))
    for w in W:
        for tail in R:
            qq = list(ps) + list(tail)
            f = factors(w, *qq)
            if f is None:
                continue
            if min(f[:n]) == 0:
                continue
            extra = any(f[n:])
            z = sum(a * (p[2] - w[2]) for a, p in zip(f, qq))
            if z + sum(f[n:]) < int(extra) and all(p[2] != base + 1 for p in ps):
                return w, qq, f
            if z > sum(f) - int(extra) and all(p[2] != -base for p in ps):
                return w, qq, f


def vec(V):
    return "![" + ",".join(map(str, V)) + "]"


def mat(M):
    return "![" + ",".join(map(vec, M)) + "]"


def adj(M):
    a = [cross(M[(i + 1) % 3], M[(i + 2) % 3]) for i in range(3)]
    return list(zip(*a))


def det3(M):
    return dot(M[0], cross(M[1], M[2]))


def move(M, t):
    D = det3(M)
    assert abs(D) == 1
    V = [[D * x for x in u] for u in adj(M)]
    return f"⟨{mat(M)},{vec(t)},{mat(V)}⟩"


def matrix(a, b, c, d):
    return tuple(zip(diff(b, a), diff(c, a), diff(d, a)))


@lru_cache(None)
def models():
    return {j: tuple(charts.sites(charts.MODELS[j])) for j in (0, 5, 6, 7, 8)}


@lru_cache(None)
def frames(j):
    out = {}
    for P in permutations(models()[j], 4):
        M = matrix(*P)
        d = abs(det3(M))
        if d:
            out.setdefault(d, []).append((P[0], M))
    return out


def fit(S):
    P = max(combinations(S, 4), key=lambda P: abs(det3(matrix(*P))))
    A = matrix(*P)
    D = det3(A)
    assert D != 0
    inv = list(zip(*adj(A)))
    for j, L in models().items():
        if len(S) > len(L):
            continue
        for q, N in frames(j).get(abs(D), []):
            B = [[dot(n, v) for v in inv] for n in N]
            if any(x % D for row in B for x in row):
                continue
            M = [[x // D for x in row] for row in B]
            t = diff(q, [dot(row, P[0]) for row in M])
            if all(tuple(z + dot(row, p) for row, z in zip(M, t)) in L for p in S):
                return j, move(M, t)
    raise ValueError(S)


# Coded base-ten coordinates with two semi-infinite outer cells.
def code(p):
    x, y, z = p
    assert -3 <= x <= 6 and -3 <= y <= 6 and -4 <= z <= 5
    return 100 * (x + 3) + 10 * (y + 3) + (z + 4)


def rule(W, ps):
    w, qq, f = test(W, ps, 4)
    i, j, k = qq
    a, c, d = f
    if len(ps) == 1 and c > 0 and d == 0:
        j, k = k, j
        c, d = d, c
    ff = int(len(ps) == 1)
    g = int(len(ps) < 3)
    assert 0 < a < 100 and 0 <= c < 100 and d >= 0
    return (
        code(i)
        + code(j) * 1000
        + code(k) * 10**6
        + code(w) * 10**9
        + 10**12 * (ff + 2 * g + 4 * (a + 100 * c + 10000 * d))
    )


@lru_cache(None)
def narrow3d(x, y, z, t):
    v = x, y, z
    R = sorted(product(range(-3, 4), repeat=3), key=lambda x: sum(map(abs, x)))
    for row in R:
        w = cross(v, row)
        if gcd(*w) != 1:
            continue
        for nxt in R:
            if dot(w, nxt) == 1:
                return move([v, row, nxt], (t, 0, 0))
    raise ValueError(v)


def solve(k, band, base=4):
    S0 = bins(k, base)
    W = [(*p, 0) for p in T] + [(*p, z) for p, z in zip(layouts()[k][1], band)]
    S = [p for p in S0 if not test(W, [p], base)]
    n = len(S)
    conflicts = [0] * n
    triples = [[0] * n for i in S]
    for i, j in combinations(range(n), 2):
        p, q = S[i], S[j]
        if test(W, [p, q], base):
            conflicts[i] |= 1 << j
            conflicts[j] |= 1 << i
    for i, j, l in combinations(range(n), 3):
        if conflicts[i] & ((1 << j) | (1 << l)) or conflicts[j] >> l & 1:
            continue
        if test(W, [S[i], S[j], S[l]], base):
            triples[i][j] |= 1 << l
            triples[j][i] |= 1 << l
            triples[i][l] |= 1 << j
            triples[l][i] |= 1 << j
            triples[j][l] |= 1 << i
            triples[l][j] |= 1 << i
    strips = []
    info = {}

    def include(G, p, how):
        m = sum(1 << i for i, q in enumerate(S) if p(*q))
        info.setdefault(m, how)
        if m and not any(not m & ~w for w in G):
            G[:] = [w for w in G if w & ~m] + [m]

    for a, b in product(range(-4, 5), repeat=2):
        if gcd(a, b) != 1:
            continue
        for c in range(-6, 7):
            include(
                strips,
                lambda x, y, z, a=a, b=b, c=c: 0 <= a * x + b * y + c <= 2,
                (a, b, 0, c),
            )
    for a, b, c in product(range(-1, 3), repeat=3):
        include(
            strips,
            lambda x, y, z, a=a, b=b, c=c: (
                -base < z <= base and 0 <= (1 - x - y) * a + x * b + y * c + z <= 2
            ),
            (b - a, c - a, 1, a),
        )
    for d in range(2, 5):
        for a, b, c in product(range(1 - d, 3), repeat=3):
            if gcd(b - a, c - a, d) == 1:
                include(
                    strips,
                    lambda x, y, z, a=a, b=b, c=c, d=d: (
                        -base < z <= base
                        and 0 <= (1 - x - y) * a + x * b + y * c + d * z <= 2
                    ),
                    (b - a, c - a, d, a),
                )
    actions = {}
    terms = {}
    vv = Counter()

    def act(v):
        if v not in actions:
            actions[v] = "mat" + str(len(actions))
        return actions[v]

    records = []

    def go(must, may, seen=()):
        vv["calls"] += 1
        for w in strips:
            if not may & ~w:
                return "(.strip " + act(narrow3d(*info[w])) + ")"
        for f, u in terms.items():
            if not may & ~f:
                return u
        piv = -1
        best = 0
        ex = 0
        G = list(chunks(must))
        cand = list(chunks(may & ~must))
        for i in cand:
            e = conflicts[i]
            for j in G:
                e |= triples[i][j]
            v = (e & may).bit_count()
            if v > best:
                piv = i
                best = v
                ex = e
        if piv < 0:
            for i in cand:
                v = sum((triples[i][j] & may).bit_count() for j in cand)
                if v > best:
                    piv = i
                    best = v
                    ex = 0
        if piv < 0:
            data = [S[i] for i in chunks(may)]
            assert all(-4 < p[2] < 5 for p in data)
            j, M = fit(data)
            terms[may] = f"(.model {j} {act(M)})"
            return terms[may]
        rules = []
        for i in chunks(ex & may):
            ps = [S[i], S[piv]]
            if not conflicts[piv] >> i & 1:
                r = next(j for j in G if triples[piv][j] >> i & 1)
                ps.append(S[r])
            rules.append(rule(W, ps))
        vv["ban"] += len(rules)
        no = go(must, may ^ (1 << piv), seen)
        yes = go(must | (1 << piv), may & ~ex, (code(S[piv]),) + seen)
        data = f"(.branch {code(S[piv])} {rules}\\n  {no}\\n  {yes})".replace(
            "\\n", "\n"
        )
        if k:
            return data
        if (
            list(chunks(may)) != list(range(n))
            and len(data) < 12500
            and "box0_" not in data
        ):
            return data
        z = "box0_" + str(len(records))
        keys = [code(S[i]) for i in chunks(may)]
        rec = f"private def {z} : Trial :=\n  {data}\n"
        rec += f"private theorem {z}_ok : {z}.check {list(map(code, W))} {keys} {list(seen)} := by\n"
        if "box0_" not in data:
            rec += "  decide +kernel\n"
        else:
            rec += f"  rw [{z}, Trial.check, Bool.and_eq_true, Bool.and_eq_true]\n  refine ⟨?_,?_,?_⟩\n"
            for a in [no, "_", yes]:
                rec += (
                    "  · "
                    + (
                        "exact " + a + "_ok"
                        if a.startswith("box0_")
                        else "decide +kernel"
                    )
                    + "\n"
                )
        records.append(rec)
        return z

    proof = go(0, (1 << n) - 1)
    first = [rule(W, [p]) for p in S0 if p not in S]
    suffix = str(k) + "".join("MPZ"[a] for a in band)
    header = """import TetraStereo.Combinatorics.GridTree

/-! Generated branch proof for a fixed system of integral height bands. -/
namespace Zakharov.Slice.Spatial.Grid
set_option maxRecDepth 8000
set_option maxHeartbeats 16000000

"""
    prefix = "b" + suffix
    lines = [f"private def {prefix}{v} : Move := {a}" for a, v in actions.items()]
    table = proof.replace(" mat", " " + prefix + "mat")
    walls = list(map(code, W))
    name = f"layout{suffix}"
    data = (
        header
        + "\n".join(lines)
        + f"""

private def {prefix}Tree : Trial :=
  {table}

theorem {name} : Checked (layouts[{k}]!).1 {walls} := by
  apply checked (drop:={first}) (t:={prefix}Tree)
  decide +kernel

assert_kernel_only {name}
end Zakharov.Slice.Spatial.Grid
"""
    )
    if k == 0:
        batch = "\n".join(records).replace(" mat", " " + prefix + "mat")
        data = (
            header
            + "\n".join(lines)
            + "\n"
            + batch
            + f"""
theorem {name} : Checked (layouts[0]!).1 {walls} := by
  apply checked (drop:={first}) (t:={proof})
  rw [check,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  exact {proof}_ok

assert_kernel_only {name}
end Zakharov.Slice.Spatial.Grid
"""
        )
    return data, suffix, vv


if __name__ == "__main__":
    root = Path(sys.argv[1])
    for k, (s, e) in enumerate(layouts()):
        for b in product(range(-1, 2), repeat=len(e)):
            data, suffix, vv = solve(k, b)
            print(k, b, suffix, vv, len(data))
            (root / ("GridSet" + suffix + ".lean")).write_text(data)
