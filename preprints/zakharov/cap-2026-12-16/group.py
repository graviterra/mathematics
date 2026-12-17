from collections import Counter
from itertools import combinations, permutations, product

import numpy as np

from hill import F, H, rank, sub

D = np.array(
    [
        d
        for d in F
        if not any(d in (sub(a, b), sub(b, a)) for a, b in combinations(H, 2))
    ]
)


def inv(a):
    b = np.hstack([a.copy(), np.eye(len(a), dtype=int)])
    for i in range(len(a)):
        j = next(k for k in range(i, len(a)) if b[k, i])
        b[[i, j]] = b[[j, i]]
        b[i] = b[i] * b[i, i] % 3
        c = b[:, i].copy()
        c[i] = 0
        b = (b - c[:, None] * b[i]) % 3
    return b[:, len(a) :]


def group():
    idx = next(
        k for k in combinations(range(len(D)), 5) if rank(map(tuple, D[list(k)])) == 5
    )
    I = inv(D[list(idx)])
    G = np.array(list(permutations(range(11), 5)))
    out = []
    ix = np.array([81, 27, 9, 3, 1])
    ok = np.zeros(243, dtype=bool)
    ok[D @ ix] = True
    ok[(-D % 3) @ ix] = True
    for signs in product((1, 2), repeat=5):
        R = (I @ (D[G] * np.array(signs)[None, :, None])) % 3
        for v in D[[i for i in range(len(D)) if i not in idx]]:
            R = R[ok[(v @ R % 3) @ ix]]
        out.extend(R)
    R = np.array(out)
    print("linear", len(R), flush=True)
    img = np.array(H) @ R % 3
    ok[:] = False
    ok[np.array(H) @ ix] = True
    gs = []
    for t in H:
        fit = np.all(ok[((img + np.array(t)) % 3) @ ix], axis=1)
        if np.any(fit):
            gs.extend((M, t) for M in R[fit])
    print("affine", len(gs), flush=True)
    f = np.array([(*v, t) for v in F for t in range(3)])
    code = {tuple(w): i for i, v in enumerate(f) for w in (v, -v % 3)}
    lookup = np.zeros(729, dtype="int16")
    for key, i in code.items():
        lookup[np.array(key) @ np.array([243, 81, 27, 9, 3, 1])] = i
    X = np.array(
        [
            np.vstack((np.column_stack((M, np.zeros(5, dtype=int))), list(t) + [1]))
            for M, t in gs
        ]
    )
    perm = lookup[
        (((X @ f.T) % 3).transpose((0, 2, 1))) @ np.array([243, 81, 27, 9, 3, 1])
    ]
    assert np.all(np.sort(perm, axis=1) == np.arange(363))
    print("first orbits", Counter(min(p) for p in perm.T))
    perm.tofile("group.bin")
    ((np.column_stack((H, np.ones(45, dtype=int))) @ f.T + 1) % 3).astype(
        "uint8"
    ).T.copy().tofile("read.bin")


if __name__ == "__main__":
    group()
