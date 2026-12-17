from collections import Counter, defaultdict

import numpy as np

from survive import R, S, get, lines


def inverse(a):
    """Propose integral matrices by rounding. Only exact products and bounds matter."""
    det = np.rint(np.linalg.det(a)).astype(np.int64)
    ns = np.flatnonzero(det)
    t = a[ns]
    d = np.abs(det[ns])
    adj = np.rint(d[:, None, None] * np.linalg.inv(t)).astype(np.int64)
    assert np.all((d >= 1) & (d <= 3840)) and np.all((adj >= -384) & (adj <= 384))
    assert np.all(adj @ t == d[:, None, None] * np.eye(a.shape[-1], dtype=np.int64))
    return ns, d, adj


def test(idx, K, N, rng):
    pts = (get(lines[idx, :5]) - 1).astype(np.int64)
    chosen = np.arange(45)[None, :]
    holes = K if K.ndim == 2 else np.column_stack((R[K], S[K]))
    miss = (holes[:, :, None] == chosen).any(axis=1)
    target = pts[holes].sum(axis=1) - pts.sum(axis=0)
    lattice = np.zeros(len(K), np.int64)
    hull = np.zeros(len(K), bool)
    for j in range(N):
        samples = rng.random((128, 45)).argpartition(6, axis=1)[:, :6]
        ns, d, adj = inverse(pts[samples[:, 1:]] - pts[samples[:, 0], None, :])
        dm = np.where(~np.any(miss[:, samples[ns]], axis=-1), d, 0)
        lattice = np.gcd(lattice, np.gcd.reduce(dm, axis=1))
        ns, d, adj = inverse(pts[samples[:, :5]])
        use = ~np.any(miss[:, samples[ns, :5]], axis=-1)
        sol = target @ adj
        hull |= (use & np.all(sol >= 0, axis=-1).T).any(axis=1)
        if np.all(hull & (lattice == 1)):
            break
    return [
        (idx, k, int(l), int(h)) for k, l, h in zip(K, lattice, hull) if l != 1 or not h
    ]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rng = np.random.default_rng(541)
    by = defaultdict(list)
    for i, k in np.loadtxt("deletions", dtype=int):
        by[i].append(k)
    rows = []
    for idx, kk in by.items():
        rows.extend(test(idx, np.array(kk), 100, rng))
    print("unresolved", len(rows), Counter((l, h) for i, k, l, h in rows))
    assert len(by) == 3363 and sum(map(len, by.values())) == 35527 and not rows
