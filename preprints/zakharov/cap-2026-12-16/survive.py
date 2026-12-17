from itertools import combinations

import numpy as np


def get(frame):
    return V[frame, :].T.astype(np.int32)


def pairs(A):
    left = np.ones(len(R), dtype=np.bool_)
    for i, j in combinations(range(5), 2):
        ids = A[:, i] * 3 + A[:, j]
        a, b, c = sorted(set(range(5)) - {i, j})
        loc = 1 << (9 * A[:, a] + 3 * A[:, b] + A[:, c])
        mask = np.zeros(9, np.int32)
        np.bitwise_or.at(mask, ids, loc)
        for t in np.where(~valid[mask])[0]:
            pts = ids == t
            mx = mask[t]
            rem = np.where(pts, loc, 0)
            left &= valid[mx ^ rem[R] ^ rem[S]]
            if not left.any():
                return np.flatnonzero(left)
    return np.flatnonzero(left)


V = np.fromfile("val.dat", np.uint8).reshape(-1, 45)
valid = np.unpackbits(np.fromfile("valid.bin", np.uint8), bitorder="little").view(
    np.bool_
)
R, S = np.array(list(combinations(range(45), 2))).T
lines = np.loadtxt("candidates", dtype=int)
if __name__ == "__main__":
    rows = []
    for i, row in enumerate(lines):
        possible = pairs(get(row[:5]))
        assert len(possible) > 0
        rows.extend((i, int(k)) for k in possible)
    print(len(rows), len({r for r, k in rows}))
    np.savetxt("deletions", np.array(rows), fmt="%d")
