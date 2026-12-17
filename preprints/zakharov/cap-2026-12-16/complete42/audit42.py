"""Cross-check orbit counts, affine row actions and all surviving slices."""

import argparse
from itertools import combinations, product
from math import factorial, prod
from pathlib import Path
from runpy import run_path

import numpy as np


def verify_action(group, values, add, cap):
    # Recover an affine map for each signed row action from five unit rows.
    forms = np.loadtxt("forms.txt", dtype=int)
    vectors = np.array(list(product(range(3), repeat=5)))
    assert forms.shape == (363, 6) and np.all((0 <= forms) & (forms < 3))
    assert forms[:, :5].any(axis=1).all()
    assert len(set(map(tuple, np.vstack((forms, -forms % 3))))) == 726
    assert np.array_equal(values, (forms[:, :5] @ cap.T + forms[:, 5, None]) % 3)
    assert np.array_equal(vectors[add], (forms[:, None, :5] + vectors[None]) % 3)
    assert np.all(np.sort(group, axis=1) == np.arange(363))
    units = [np.flatnonzero((forms == x).all(1))[0] for x in np.eye(6, dtype=int)[:5]]
    lookup = np.full(243, -1, dtype=int)
    digits = 3 ** np.arange(4, -1, -1)
    lookup[(cap % 3) @ digits] = np.arange(42)
    signs = np.array(list(product((-1, 1), repeat=5)))
    for g in group:
        images = (signs[:, None] * values[g[units]].T[None]) % 3
        mappings = lookup[images @ digits]
        for h in mappings[(np.sort(mappings) == np.arange(42)).all(1)]:
            image = values[:, h]
            if np.all((values[g] == image).all(1) | (values[g] == -image % 3).all(1)):
                break
        else:
            raise ValueError("No affine lift of row action")


def burnside(group, add, fixed_counts):
    # Reuse the span DP from the 45-point screen, with the 288-element group.
    lookup = {g.tobytes(): i for i, g in enumerate(group)}
    assert len(lookup) == len(group)
    identity = lookup[np.arange(363, dtype=group.dtype).tobytes()]
    mul = np.array([[lookup[h.tobytes()] for h in group[:, g]] for g in group])
    assert np.all((mul == identity).sum(axis=1) == 1)
    inverse = np.argmax(mul == identity, axis=1)
    visited = set()
    totals = np.zeros(5, dtype=np.int64)
    for i, g in enumerate(group):
        if i in visited:
            continue
        conjugates = set(mul[mul[:, i], inverse])
        assert i in conjugates and conjugates.isdisjoint(visited)
        visited.update(conjugates)
        if i == identity:
            fixed = [prod(243 - 3**j for j in range(d)) * 3**d // (2**d * factorial(d))
                     for d in range(1, 6)]
        else:
            fixed = fixed_counts(g, add)
        totals += len(conjugates) * np.asarray(fixed)
    assert len(visited) == len(group) and (totals % len(group) == 0).all()
    return totals // len(group)


def verify_survivors(group, values, add, table, audit):
    rows = np.loadtxt("candidates", dtype=int)
    assert rows.shape == (3770, 5)
    assert np.all((0 <= rows) & (rows < 363)) and np.all(np.diff(rows, axis=1) > 0)
    assert len(set(map(tuple, rows))) == len(rows)
    for ids in rows:
        assert audit["extend"]((0,), ids, add) is not None
        assert min(map(tuple, np.sort(group[:, ids], axis=1))) == tuple(ids)
    xyz = (values[rows] + 1) % 3
    for p, q in combinations(range(5), 2):
        a, b, c = [xyz[:, h] for h in range(5) if h != p and h != q]
        fixed = 3 * xyz[:, p] + xyz[:, q]
        masks = np.zeros((len(rows), 9), dtype=np.int64)
        np.add.at(masks, (np.arange(len(rows))[:, None], fixed), 1 << (9*a + 3*b + c))
        assert audit["accepted"](table, masks).all()
    print(len(rows), "canonical frames,", 90 * len(rows), "slices checked")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parent = Path(__file__).resolve().parents[1]
    parser.add_argument("--lower", default=parent / "lower.py")
    parser.add_argument("--audit", default=parent / "audit.py")
    parser.add_argument("--valid", default="../valid.bin")
    args = parser.parse_args()
    cap = np.asarray(run_path(str(args.lower))["points"])
    audit = run_path(str(args.audit))
    group = np.fromfile("perm.dat", np.uint16).reshape(288, 363)
    add = np.fromfile("plus.dat", np.uint8).reshape(363, 243)
    raw = np.fromfile("val.dat", np.uint8).reshape(363, 42)
    assert raw.max() < 3
    values = (raw.astype(np.int64) - 1) % 3
    table = np.fromfile(args.valid, np.uint8)
    progress = np.loadtxt("progress", dtype=np.int64)
    verify_action(group, values, add, cap)
    counts = burnside(group, add, audit["fixed_counts"])
    assert np.array_equal(progress[:, 0], np.unique(group.min(axis=0)))
    assert np.all(np.diff(group.min(axis=0).astype(int)) >= 0)
    assert np.all(np.diff(progress[:, 1:], axis=0) >= 0)
    assert np.array_equal(counts, progress[-1, 1:6])
    assert progress[-1, 6] == 3770
    print("Burnside orbits", *counts)
    audit["audit_masks"](table)
    verify_survivors(group, values, add, table, audit)


if __name__ == "__main__":
    main()
