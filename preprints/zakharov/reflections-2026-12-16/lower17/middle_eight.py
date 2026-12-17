"""Exact eight-label middle section replay. Requires NumPy and Python 3.10+.
Only signed 64-bit integral arrays and arbitrary-precision Python integers.
See MIDDLE_EIGHT.md for the geometric lemmas and coefficient bounds.
"""

import itertools as it
import json
import math
from collections import Counter
from functools import lru_cache
from pathlib import Path

import numpy as np

if np.dtype(int).itemsize < 8:
    raise RuntimeError("Requires 64-bit NumPy ints")
if not __debug__:
    raise RuntimeError("Please enable assertions")


def adjugate(M):
    a, b, c = M
    return np.column_stack([np.cross(b, c), np.cross(c, a), np.cross(a, b)])


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cr(a, b):
    x, y, z = a
    u, v, w = b
    return (y * w - z * v, z * u - x * w, x * v - y * u)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


zero = (0, 0, 0)


@lru_cache(maxsize=100000)
def good4(a, b, c, d):
    y, z, t = sub(b, a), sub(c, a), sub(d, a)
    if dot(t, cr(y, z)):
        return True
    return zero in (cr(y, sub(d, c)), cr(z, sub(d, b)), cr(t, sub(c, b)))


@lru_cache(maxsize=20000)
def valid(A):
    for a, b, c in it.combinations(A, 3):
        n = cr(sub(a, b), sub(a, c))
        if n == zero:
            return False
        if sum(dot(n, x) == dot(n, a) for x in A) > 4:
            return False
    return all(good4(*p) for p in it.combinations(A, 4))


def det(x, y, z, w):
    u, v, t = y - x, z - x, w - x
    return int(np.dot(np.cross(u, v), t))


def masks(X, m):
    n = len(X)
    forb = [[] for _ in X]
    for b in m["blocks"]:
        a = sorted(b)
        forb[a[-1]].append(sum(1 << j for j in a[:-1]))

    def rec(k, j0, u, a):
        if k <= 0:
            yield a
            return
        for j in range(j0, n - k + 1):
            if not any((v & u) == v for v in forb[j]):
                yield from rec(k - 1, j + 1, u | (1 << j), a + (j,))

    return rec(8, 0, 0, ())


def widths(X):
    x = X - X[0]
    v, u, w = next(
        (x[i], x[j], x[k])
        for i, j, k in it.combinations(range(1, len(x)), 3)
        if det(x[0], x[i], x[j], x[k])
    )
    m = np.array([v, u, w])
    adj = adjugate(m)
    b = int(m[0] @ adj[:, 0])
    C = np.array(list(it.product(range(3), repeat=4)))
    F = (C[:, 1:] - C[:, :1]) @ adj.T
    s = (F % b == 0).all(axis=1)
    F = F[s] // b
    K = C[s, 0]
    W = F @ x.T + K[:, None]
    idx = (W.min(axis=1) == 0) & (W.max(axis=1) == 1)
    if idx.any():
        return "width"
    idx = (W.min(axis=1) == 0) & (W.max(axis=1) == 2)
    D = {tuple(a): f for a, f in zip(W[idx], F[idx])}
    for a, f in D.items():
        for c, g in D.items():
            if (
                tuple(2 - i - j for i, j in zip(a, c)) in D
                and math.gcd(*map(int, np.cross(f, g))) == 1
            ):
                return "D"
    return "exc"


def match(X, Y):
    A = X - X[0]
    I = [0] + list(
        next(t for t in it.combinations(range(1, len(X)), 3) if det(*X[[0, *t]]))
    )
    W = A[I[1:]]
    adj = adjugate(W)
    b = int(W[0] @ adj[:, 0])

    for p in it.permutations(Y, 4):
        if abs(det(*p)) != abs(b):
            continue
        D = adj @ (np.array(p[1:]) - p[0])
        if (D % b == 0).all() and set(map(tuple, A @ (D // b) + p[0])) == set(
            map(tuple, Y)
        ):
            return True
    return False


def facets(X):
    f = set()
    for i, j, k in it.combinations(X, 3):
        n = np.cross(j - i, k - i)
        if not n.any():
            continue
        n = n // math.gcd(*n)
        W = (X - i) @ n
        if W.min() == 0:
            f.add((*n, -n @ i))
        if W.max() == 0:
            f.add((*-n, n @ i))
    return np.array(sorted(f))


def grid(a, b):
    return np.array(
        list(it.product(*(range(i, j + 1) for i, j in zip(a, b)))), dtype=np.int64
    )


def spectrum(X):
    P = list(map(tuple, X.tolist()))
    return tuple(
        sorted(
            abs(dot(sub(q, p), cr(sub(r, p), sub(s, p))))
            for p, q, r, s in it.combinations(P, 4)
        )
    )


def models(path):
    data = json.loads(Path(path).read_text())
    assert len(data) == 12
    signatures = set()
    for record in data:
        X = np.array(record["points"], dtype=np.int64)
        assert all(abs(p) <= 6 for a in record["points"] for p in a)
        assert np.abs(X).max() <= 6 and len(X) <= 23 and X.shape[1] == 3
        sig = spectrum(X)
        assert sig[-1] > 0 and sig not in signatures
        signatures.add(sig)
        F = facets(X)
        Y = grid(X.min(axis=0), X.max(axis=0))
        V = Y @ F[:, :3].T + F[:, 3]
        accepted = V.min(axis=1) >= 0
        assert not (V.min(axis=1) > 0).any()
        assert sorted(Y[accepted].tolist()) == sorted(X.tolist())
        Z = V[accepted] == 0
        assert Z[Z.sum(axis=1) == 1].any(axis=0).all()
        P = list(map(tuple, X.tolist()))
        for block in record["blocks"]:
            assert len(block) == len(set(block)) and all(0 <= i < len(X) for i in block)
            assert not valid(tuple(P[i] for i in sorted(block)))
        yield X, record


def exceptional(path):
    seen = Counter()
    multiplicity = Counter()
    reps = {}
    for X, m in models(path):
        for a in masks(X, m):
            Y = X[list(a)]
            k = widths(Y)
            seen[k] += 1
            if k != "exc":
                continue
            s = spectrum(Y)
            if s in reps:
                assert match(reps[s], Y)
            else:
                reps[s] = Y
            multiplicity[s] += 1
    print(
        "Masks",
        seen,
        "exceptional multiplicities",
        list(multiplicity.values()),
        flush=True,
    )
    assert list(multiplicity.values()) == [23, 21, 1, 10, 21]
    return list(reps.values())


def blockers(X):
    F = facets(X)
    G = F[:, :3]
    c = F[:, 3]
    H = []
    for x in X:
        h = G @ x + c
        H.append(np.column_stack([G[h == 0], 2 * c[h == 0]]))
    for y in it.product(
        *(range(i - 2, j + 3) for i, j in zip(X.min(axis=0), X.max(axis=0)))
    ):
        V = G @ y + c
        hi = V > 0
        lo = V < 0
        B = np.column_stack([G, 2 * c])
        A = np.concatenate(
            (
                np.column_stack([G[lo], 2 * c[lo] - 2 * V[lo]]),
                B[V == 0],
                *[B[i] * V[hi, None] - B[hi] * V[i] for i in np.where(lo)[0]],
            )
        )
        H.append(A)
    return H


def shell(X, R):
    H = blockers(X)
    L = np.array([len(A) for A in H])
    J = L.cumsum() - L
    assert min(L) > 0
    H = np.vstack(H)
    a = 2 * X.min(axis=0) - R
    b = 2 * X.max(axis=0) + R
    counts = Counter()

    def cover(u, v, n):
        B = H[:, :3] @ u + (2**n) * H[:, 3] + np.maximum(0, H[:, :3]) @ (v - u)
        if (np.maximum.reduceat(B, J) < 0).any():
            counts[n] += 1
            return
        if n == 12:
            raise ValueError(u, v)
        k = np.argmax(v - u)
        m = np.zeros(3, dtype=int)
        m[k] = v[k] - u[k]
        cover(2 * u, 2 * v - m, n + 1)
        cover(2 * u + m, 2 * v, n + 1)

    for k in range(3):
        for end in [a, b]:
            u = a.copy()
            v = b.copy()
            u[k] = v[k] = end[k]
            cover(u, v, 0)
    return counts


def rows(X):
    return np.vstack([X.T, np.ones(len(X), dtype=int)]).T


def sums(X, R):
    F = facets(X)
    G = F[:, :3]
    c = F[:, 3]
    L = rows(X) @ F.T
    cand = np.array(
        list(
            it.product(
                *(
                    range(-R + 2 * x, 1 + R + 2 * y)
                    for x, y in zip(X.min(axis=0), X.max(axis=0))
                )
            )
        )
    )
    M = cand @ G.T + 2 * c
    keep = np.ones(len(cand), dtype=bool)
    for row in L:
        keep &= (M[:, row == 0] > 0).any(axis=1)
    cand = cand[keep]
    M = M[keep]
    if not len(cand):
        return cand
    Y = np.array(
        list(
            it.product(
                *(
                    range(i, j + 1)
                    for i, j in zip(
                        cand.min(axis=0) // 2 - 1, cand.max(axis=0) // 2 + 2
                    )
                )
            )
        )
    )
    assert np.abs(Y).max() <= 12
    for y in Y:
        V = G @ y + c
        keep = np.ones(len(cand), dtype=bool)
        mx = np.where(V < 0)[0]
        mn = np.where(V > 0)[0]
        # λ≥0, V−λM > 0, M = 2F(R), V=F(y) represents y interior if λ<1/2
        if len(mx):
            keep &= ((M[:, mx] - 2 * V[mx]) < 0).all(axis=1)
        if (V == 0).any():
            keep &= (M[:, V == 0] < 0).all(axis=1)
        if not np.any(keep):
            continue
        for i in mx:
            ok = np.nonzero(keep)[0]
            keep[ok] &= (V[i] * M[ok][:, mn] > V[mn] * M[ok][:, i, None]).all(axis=1)
        cand = cand[~keep]
        M = M[~keep]
    return cand


def cross_midpoints(X, S):
    keep = np.ones(len(S), dtype=bool)
    for x, y in it.combinations(X, 2):
        keep &= np.any(np.cross(S - 2 * x, y - x), axis=1) | np.all(S == x + y, axis=1)
    return S[keep]


def fronts(S, left, r):
    V = [tuple(map(int, x)) for x in S]
    assert V == sorted(set(V))
    D = {}
    for i, x in enumerate(V):
        for j, y in enumerate(V[:i]):
            d = tuple(a - b for a, b in zip(x, y))
            D[d] = D.get(d, 0) | (1 << j)
    # reserve at least r possible B
    out = []

    def rec(A, K, U):
        if len(A) == left:
            out.append((A, K))
            return
        for i, (d, M) in enumerate(U):
            N = M & K
            if N.bit_count() < r:
                continue
            UU = U[i + 1 :]
            if len(UU) < left - len(A) - 1:
                return
            if len(A) + 1 < left:
                UU = [(e, L) for e, L in UU if (L & N).bit_count() >= r]
                if len(UU) < left - len(A) - 1:
                    continue
            rec(A + [d], N, UU)

    rec(
        [(0, 0, 0)],
        2 ** len(V) - 1,
        sorted((e, L) for e, L in D.items() if L.bit_count() >= r),
    )
    return out


def normals(X):
    seen = set()
    out = []
    for x, y, z in it.combinations(X, 3):
        f = cr(sub(x, y), sub(x, z))
        if f == zero:
            continue
        d = math.gcd(*f)
        f = tuple(q // d for q in f)
        if f in seen or tuple(-a for a in f) in seen:
            continue
        seen.add(f)
        out.append(f)
    return out


def hyperplanes(X, A, B):
    for f in normals(X) + normals(A) + normals(B):
        H = {}
        for i, L in enumerate([A, X, B]):
            P = H[i] = {}
            for x in L:
                P.setdefault(dot(x, f), []).append(x)
        for u, U in H[0].items():
            for v, V in H[2].items():
                if (u + v) % 2:
                    continue
                C = H[1].get((u + v) // 2, [])
                if len(U) + len(V) + len(C) > 9:
                    return "ge10"
                if len(U) + len(V) + len(C) == 9 and (
                    (len(U) - len(V)) % 3 or any(sum(k) % 3 for k in zip(*(U + V + C)))
                ):
                    return "nine"
    return "pass"


def check(X, S, left, r):
    X = [tuple(map(int, x)) for x in X]
    T = [tuple(map(int, x)) for x in S]
    c = Counter()
    for A, K in fronts(S, left, r):
        if not valid(tuple(A)):
            continue
        c["goodA"] += 1
        for B in it.combinations([z for i, z in enumerate(T) if (K >> i) & 1], r):
            if r == 9 and any(sum(k) % 3 for k in zip(*B)):
                continue
            if not valid(B):
                continue
            c["goodB"] += 1
            c[hyperplanes(X, A, B)] += 1
    return c


if __name__ == "__main__":
    import sys

    path = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).resolve().parent.parent / "nextphase/note/ten.json"
    )
    for i, X in enumerate(exceptional(path), 1):
        assert np.abs(X).max() <= 4
        counts = shell(X, 8)
        S = cross_midpoints(X, sums(X, 8))
        print(
            "Class",
            i,
            X.tolist(),
            "shell leaves",
            sum(counts.values()),
            "depth",
            max(counts),
            "sums",
            len(S),
            flush=True,
        )
        assert len(S) == [50, 66, 31, 52, 56][i - 1]
        for m in [4, 5, 6]:
            stats = check(X, S, m, 13 - m)
            print((m, 8, 13 - m), dict(stats), flush=True)
            assert not stats["pass"]
