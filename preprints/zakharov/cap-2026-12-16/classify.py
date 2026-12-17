"""Finish the complete 42-cap census. Recheck the winners without any mask table."""

from fractions import Fraction
from functools import cache
from itertools import combinations, product
from pathlib import Path

import numpy as np

from interior import inverse

WINNERS = [3752, 3754, 3756, 3757, 3758, 3760, 3766, 3768]
SHORT = {
    2831: ([6, 8], [6, 22, 24, 32, 40]),
    3227: ([4, 32], [4, 6, 22, 34, 36]),
    3239: ([6, 36], [4, 18, 18, 20, 36]),
    3483: ([24], [0, 24, 25, 25, 30]),
    3600: ([7, 37], [19, 21, 35, 37, 37]),
    3769: ([6, 36], [4, 18, 18, 20, 36]),
}


def reject(A, rng, tries=10):
    n, m = A.shape
    if n < m + 2:
        return False
    gcd = 0
    balanced = False
    for i in range(tries):
        samples = rng.random((128, n)).argpartition(m + 1, axis=1)[:, : m + 1]
        _, d, _ = inverse(A[samples[:, 1:]] - A[samples[:, 0], None, :])
        gcd = np.gcd(gcd, np.gcd.reduce(d))
        _, _, adj = inverse(A[samples[:, :m]])
        balanced |= np.all((-A.sum(axis=0)) @ adj >= 0, axis=1).any()
        if gcd == 1 and balanced:
            return True
    return False


def short(i, X):
    if i in SHORT:
        a, b = SHORT[i]
        assert (len(a), len(b)) in ((1, 5), (2, 5)) and len(set(a + b)) > 1
        assert np.array_equal(len(b) * X[a].sum(axis=0), len(a) * X[b].sum(axis=0))
        return True
    if i == 3588:
        return reject(X, np.random.default_rng(198), 500)
    quad = np.array(list(combinations(range(42), 4)))
    total = X[quad].sum(axis=1)
    labels = {tuple(p) for p in 4 * X}
    return any(tuple(s) in labels for s in total[np.all(total % 4 == 0, axis=1)])


@cache
def box(r, m):
    return np.array(list(product(range(-r, r + 1), repeat=m)), dtype=np.int64)


def safe(A):
    if len(A) <= 1:
        return True
    for p in (2, 3, 4, 5):
        values = (box(p // 2, A.shape[1]) @ A.T) % p
        if np.any(np.all(values == values[:, 0, None], axis=1) & (values[:, 0] != 0)):
            return True
    for r in (1, 2, 3):
        values = box(r, A.shape[1]) @ A.T
        boundary = np.all(values[np.all(values >= 0, axis=1)] == 0, axis=0)
        if not np.all(boundary):
            return safe(A[boundary])
    return False


def direct(X):
    assert len(set(map(tuple, X))) == 42 and np.all(np.abs(X) <= 1)
    for q in box(1, 5):
        face = X[np.all((q == 0) | (X == q), axis=1)]
        assert safe(face[:, q == 0])


def projector(X):
    B = np.column_stack([X, np.ones(42, dtype=np.int64)])
    G = B.T @ B
    d = round(np.linalg.det(G))
    A = np.rint(np.linalg.inv(G) * d).astype(np.int64)
    assert 0 < d < 10**12 and np.all((A >= -(10**12)) & (A <= 10**12))
    assert np.array_equal(A @ G, np.eye(6, dtype=np.int64) * d)
    return tuple(Fraction(int(a), d) for a in (B @ A @ B.T).flat)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    forms = (
        np.fromfile("complete42/val.dat", np.uint8).reshape(363, 42).astype(np.int64)
        - 1
    )
    frames = np.loadtxt("complete42/candidates", dtype=int)
    assert frames.shape == (3770, 5)
    rng = np.random.default_rng(20261216)
    classes = {}
    reps = []
    for i, u in enumerate(frames):
        X = forms[u].T
        if i in WINNERS:
            direct(X)
            reps.append(X)
            P = projector(X)
            fingerprint = tuple(sorted(P[::43]))
            if fingerprint in classes:
                assert classes[fingerprint][0] == P
            else:
                classes[fingerprint] = (P, [])
            classes[fingerprint][1].append(i)
            continue
        if reject(X, rng):
            continue
        if any(
            reject(np.delete(X[X[:, j] == s], j, axis=1), rng)
            for j in range(5)
            for s in (-1, 1)
        ):
            continue
        assert short(i, X), i
    groups = [ids for P, ids in classes.values()]
    assert groups == [[3752, 3758], [3754, 3760], [3756], [3757], [3766], [3768]]
    for a, b in ((4, 0), (5, 1)):
        x, y, z, w, h = reps[a].T
        assert np.array_equal(np.column_stack((x, -y-z, y, w, h)), reps[b])
    path = Path(__file__).with_name("layouts.txt")
    assert np.array_equal(np.loadtxt(path, dtype=int), np.vstack(reps))
    print(
        "Complete cap: 3770 frames, 8 signed layouts, 6 rational affine types", groups
    )


if __name__ == "__main__":
    main()
