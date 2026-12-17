"""Enumerate the full affine symmetry group of the complete 42-point cap."""

import argparse
from itertools import product
from pathlib import Path
from runpy import run_path

import numpy as np


def affine_group(cap, forms):
    # Three functionals with level sizes 12,15,15 and two with sizes 6,16,20
    # form a basis. An automorphism pulls each back to an affine functional
    # with the same ordered histogram. Test all such choices against the cap.
    basis = np.array([
        [0, 0, 0, 0, 1],
        [1, 1, 0, 0, 0],
        [1, 2, 0, 0, 0],
        [0, 0, 0, 1, 0],
        [0, 0, 1, 1, 0],
    ])
    inverse = np.array([
        [0, 2, 2, 0, 0],
        [0, 2, 1, 0, 0],
        [0, 0, 0, 2, 1],
        [0, 0, 0, 1, 0],
        [1, 0, 0, 0, 0],
    ])
    assert np.array_equal((basis @ inverse) % 3, np.eye(5))
    target = basis @ cap[:, :5].T % 3
    signed = np.vstack((forms, -forms % 3))
    readings = signed @ cap.T % 3
    assert np.all(readings.max(axis=1) != readings.min(axis=1))
    choices = [np.flatnonzero((np.sort(readings) == np.sort(row)).all(1)) for row in target]
    candidates = np.array(list(product(*choices)))
    assert len(candidates) == 1944
    weights = 3 ** np.arange(4, -1, -1)
    images = readings[candidates].transpose(0, 2, 1) @ weights
    keep = (np.sort(images, axis=1) == np.sort(weights @ target)).all(axis=1)
    group = inverse @ signed[candidates[keep]] % 3
    # The images contain the whole affinely spanning cap, so are nonsingular.
    assert len(group) == 288
    homogeneous = np.zeros((len(group), 6, 6), dtype=int)
    homogeneous[:, :5] = group
    homogeneous[:, 5, 5] = 1
    return homogeneous


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lower", nargs="?", default=Path(__file__).resolve().parents[1] / "lower.py")
    args = parser.parse_args()
    points = np.array(run_path(str(args.lower))["points"], dtype=int)
    assert points.shape == (42, 5)
    cap = np.column_stack((points % 3, np.ones(42, dtype=int)))
    vectors = np.array(list(product(range(3), repeat=5)))
    directions = vectors[vectors[np.arange(243), np.argmax(vectors != 0, axis=1)] == 1]
    forms = np.array([(*v, t) for v in directions for t in range(3)])
    assert len(forms) == 363
    group = affine_group(cap, forms)

    # Encode an affine form and its negative with a single identifier.
    weights = 3 ** np.arange(5, -1, -1)
    code = np.full(729, -1, dtype=int)
    code[forms @ weights] = code[(-forms % 3) @ weights] = np.arange(363)
    action = code[((forms @ group) % 3) @ weights]
    assert (np.sort(action, axis=1) == np.arange(363)).all()
    minima = action.min(axis=0)
    order = np.lexsort((minima, -np.bincount(minima)[minima]))
    action = np.argsort(order)[action[:, order]]
    rows = forms[order]
    val = ((rows @ cap.T + 1) % 3).astype(np.uint8)
    addition = (rows[:, None, :5] + vectors[None, :, :]) % 3
    add = (addition @ weights[1:]).astype(np.uint8)
    action.astype(np.uint16).tofile("perm.dat")
    val.tofile("val.dat")
    add.tofile("plus.dat")
    np.savetxt("forms.txt", rows, fmt="%d")
    print("1944 possible affine pullbacks, 288 cap automorphisms")
    print("Orbit minima", *np.unique(action.min(axis=0)))


if __name__ == "__main__":
    main()
