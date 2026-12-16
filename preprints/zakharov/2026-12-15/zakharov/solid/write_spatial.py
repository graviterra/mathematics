"""Generate the spatial dispatch certificates and the corner-case trees.

Run with an output directory argument and with GeoTinyMask, slices,
write_slices and ten.json in the same directory as this script. This
proposer is outside the proof boundary. Lean checks the trees from their
root masks, including each change of coordinates and each discarded lift.
"""

import json
import sys
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path

import slices
from GeoTinyMask import DIRECTIONS, GRID, det, shape
from slices import cross, dot
from slices import search as solve
from write_slices import mat, vec


def hull(s):
    def line(l):
        r = []
        for p in l:
            while len(r) > 1 and det(r[-2], r[-1], p) <= 0:
                r.pop()
            r.append(p)
        return r[:-1]

    return tuple(line(s) + line(s[::-1]))


def narrow(h):
    for x, y in DIRECTIONS:
        z = [x * u + y * v for u, v in h]
        if max(z) - min(z) < 3:
            return True
    return False


def ins(h):
    return [p for p in GRID if all(det(a, b, p) > 0 for a, b in zip(h, h[1:] + h[:1]))]


def closure(h):
    return [p for p in GRID if all(det(a, b, p) >= 0 for a, b in zip(h, h[1:] + h[:1]))]


A, B, C = T0 = ((0, 0), (3, 0), (0, 3))
Q = (1, 1)
S = closure(T0)


def miss(a, b, c, H):
    P = Q
    terms = [det(P, b, c), det(a, P, c), det(a, b, P)]
    if not min(terms) >= 0 and not max(terms) <= 0:
        return False
    if sum(terms) < 0:
        terms = [-t for t in terms]
    Z = sum(t * H[p] for t, p in zip(terms, (a, b, c)))
    return not 0 <= Z <= sum(terms)


def initial(a, b, c, k):
    H = {A: a - k, B: b - k, C: c - k}
    out = []
    for p in S:
        for z in range(-6, 7):
            L = list(H.items()) + [(p, z)]
            ok = True
            for triple in combinations(L, 3):
                U = dict(triple)
                if len(U) == 3 and miss(*U, U):
                    ok = False
            if ok:
                out.append((*p, z))
    return [(*p, h) for p, h in H.items()], out


def forbidden(P):
    out = []
    for triple in combinations(P, 3):
        U = {p[:2]: p[2] for p in triple}
        if len(U) == 3 and miss(*U, U):
            out.append(frozenset(triple))
    return out


def narrow3(P):
    for z in range(1, 4):
        for x, y in product(range(-5, 6), repeat=2):
            H = [x * u + y * v + z * w for u, v, w in P]
            if max(H) - min(H) <= 2:
                return x, y, z, -min(H)


models = json.loads(Path(slices.__file__).with_name("ten.json").read_text())


def move(M, t):
    D = dot(M[0], cross(M[1], M[2]))
    assert abs(D) == 1
    adj = [cross(M[(i + 1) % 3], M[(i + 2) % 3]) for i in range(3)]
    V = [[D * x for x in u] for u in zip(*adj)]
    return f"⟨{mat(M)},{vec(t)},{mat(V)}⟩"


def rec(M, P, F):
    n = narrow3(P)
    if n:
        _x, _y, z, t = n
        assert z == 1
        return f"(.thin {move([n[:3], (1, 0, 0), (0, 1, 0)], (t, 0, 0))})"
    if not F:
        idx, A, t = solve(sorted(P), models)
        assert idx >= 0
        return f"(.fit {idx} {move(A, t)})"
    C = Counter(p for f in F for p in sorted(f) if p not in M)
    assert C
    p = max(C, key=C.get)
    a = rec(M, P - {p}, [f for f in F if p not in f])
    M = M | {p}
    bad = {}
    for f in F:
        if len(f - M) == 0:
            raise ValueError(f)
        if len(f - M) == 1:
            (q,) = f - M
            u, v = sorted(f & M)
            A, B, C = [j[:2] for j in [q, u, v]]
            w = [det(Q, B, C), det(A, Q, C), det(A, B, Q)]
            if sum(w) < 0:
                w = [-s for s in w]
            bad[q] = f"(.drop (1,1,0) {q} {u} {v} {w[0]} {w[1]} {w[2]}"
    b = rec(M, P - set(bad), [f for f in F if not f & bad.keys()])
    for q, v in bad.items():
        b = f"{v}\n  {b})"
    return f"(.cut {p}\n  {a}\n  {b})"


def aff(h, o, a, b):
    d = det(o, a, b)
    return tuple(sorted((det(o, p, b) // d, det(o, a, p) // d) for p in h))


T = [(0, 0), (1, 0), (0, 1)]


def case(k):
    s = k - 1 if k < 4 else 2
    a, b, c = ((1, 1), (1, 2), (2, 1)) if k < 4 else ((1, 2), (1, 3), (2, 1))
    D = det(a, b, c)
    return sorted((det(a, p, c) // D, det(a, b, p) // D) for p in GRID if shape(s, *p))


L = [
    (case(0), []),
    ([p for p in case(1) if p != (0, -2)], [(-1, 0)]),
    (case(1), [(-1, 0), (0, -1)]),
    (case(2), [(0, -1)]),
    (case(3), [(0, -1), (2, 0)]),
]


def trans(t):
    a, b, c = t
    D = det(a, b, c)
    assert abs(D) == 1
    x, y = (
        ((c[1] - a[1]) // D, (a[0] - c[0]) // D),
        ((a[1] - b[1]) // D, (b[0] - a[0]) // D),
    )
    M = [(*x, 0), (*y, 0), (0, 0, 1)]
    z = (-(x[0] * a[0] + x[1] * a[1]), -(y[0] * a[0] + y[1] * a[1]), 0)
    return move(M, z)


def cert(p, h):
    for a, b in permutations(h, 2):
        D = det(p, a, b)
        if D <= 0:
            continue
        for c, d in combinations(h, 2):
            r, s = det(p, b, c), det(p, c, a)
            u, v = det(p, b, d), det(p, d, a)
            for f, g in [(1, 0), (0, 1)] + [
                (i, j) for i in range(1, 7) for j in range(1, 7)
            ]:
                x, y = f * r + g * u, f * s + g * v
                if min(x, y) > 0:
                    return f"⟨{a},{b},{c},{d},{x},{y},{D * f},{D * g}⟩"
    raise ValueError((p, h))


def h3(H):
    return hull(sorted(H)) if len(H) > 2 else H


def test(may, must):
    for x, y in DIRECTIONS:
        z = [x * a + y * b for a, b in may]
        if max(z) - min(z) <= 2:
            a, b = next((u, v) for u, v in GRID if x * v - y * u == 1)
            M = move([(x, y, 0), (a, b, 0), (0, 0, 1)], (-min(z), 0, 0))
            return f"(.thin {M})"
    h = h3(must)
    if len(h) < 3 or narrow(h):
        return
    c = ins(h)
    if len(c) == 1:
        o, a, b = h
        t = (
            o,
            ((2 * o[0] + a[0]) // 3, (2 * o[1] + a[1]) // 3),
            ((2 * o[0] + b[0]) // 3, (2 * o[1] + b[1]) // 3),
        )
        if all(x >= 0 and y >= 0 and x + y <= 3 for x, y in aff(may, *t)):
            return f"(.tri {trans(t)})"
    for j, (s, e) in enumerate(L):
        for t in permutations(c, 3):
            if abs(det(*t)) != 1:
                continue
            if set(aff(may, *t)) <= set(s) and set(e) <= set(aff(c, *t)):
                w = ",".join(cert(p, aff(h, *t)) for p in T + e)
                return f"(.frame {trans(t)} {j} [{w}])"


def generate(k):
    S = tuple(p for p in GRID if shape(k, *p))

    def go(may, must):
        v = test(may, must)
        if v:
            return v
        C = set(h3(may)) - set(must)
        assert C, (may, must)

        def score(p):
            H = h3([u for u in may if u != p])
            d = len(ins(H))
            R = h3(must + (p,))
            return (
                narrow(H),
                -d,
                len(ins(R)) if len(R) > 2 else 0,
                sum(abs(det(a, b, p)) for a, b in combinations(must, 2)),
                p,
            )

        p = max(C, key=score)
        return (
            f"(.cut {p}\n"
            + go(tuple(q for q in may if q != p), must)
            + "\n"
            + go(may, must + (p,))
            + ")"
        )

    return go(S, ())


def write(output):
    cs = ",\n".join("  " + str(case(k)) for k in range(5))
    (
        output / "SpatCharts.lean"
    ).write_text(f"""import TetraStereo.Combinatorics.SpatBand

/-! Horizontal charts in coordinates at a unimodular triangle of interior sites. -/
namespace Zakharov.Slice.Spatial

def charts : List (List (ℤ × ℤ)) := [
{cs}
]

end Zakharov.Slice.Spatial
""")
    for i in range(4):
        k = ".triangle" if i == 0 else f"(.compact {i - 1} (by decide))"
        (
            output / f"SpatPlanar{i}.lean"
        ).write_text(f"""import TetraStereo.Combinatorics.SpatDispatchCheck

/-! The horizontal support tree, replayed by the kernel. -/
namespace Zakharov.Slice.Spatial
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
theorem horizontal{i} : Dispatched {k} :=
  ⟨{generate(i - 1)},by decide +kernel⟩
end Zakharov.Slice.Spatial
""")
    i = 0
    for b, c, k in product(range(3), range(3), range(-1, 3)):
        if not 3 * k <= b + c <= 3 * k + 3:
            continue
        M, P = initial(0, b, c, k)
        t = rec(set(M), set(P), forbidden(P))
        a, h, g = (p[2] for p in M)
        (
            output / f"SpatCase{i}.lean"
        ).write_text(f"""import TetraStereo.Combinatorics.SpatSimplex

/-! A normalized corner case, replayed by the kernel. -/
namespace Zakharov.Slice.Spatial.Simplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
theorem complete{i} : Cased ({a}) ({h}) ({g}) :=
  ⟨{t},by decide +kernel⟩
end Zakharov.Slice.Spatial.Simplex
""")
        i += 1
    if i != 12:
        raise ValueError(i)


if __name__ == "__main__":
    write(Path(sys.argv[1]))
