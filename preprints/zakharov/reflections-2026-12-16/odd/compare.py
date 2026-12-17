"""Verify affine separation from the 54 cube templates and the Edel coordinates."""

import json
import sys
from pathlib import Path

from check_doubles import SITES

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent / "plane"))
from check_affine import fingerprint, sites, templates


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    data = json.loads((HERE / "witnesses.json").read_text())
    assert len(data) == 3
    # These coordinates occur in the source of the dimension-five lower bound.
    z = [-1, -1, 0, 1, 1, 0, -1, 0, 0, -1, 1, 0, 0, 1]
    u = [-1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1]
    v = [0, -1, -1, 0, 1, 1, 0, 0, -1, -1, 0, 0, 1, 1]
    edel = [
        (1, x, int(x == 0) - int(i >= 6), z[i], u[i], v[i])
        for x in (-1, 0, 1)
        for i in range(14)
    ]
    transformed = {(z - u, v, x, -y, z + u - v) for _, x, y, z, u, v in edel}
    family = {
        (*base, int(h) * (1 if base[0] or base[1] else 2))
        for base, hs in zip(SITES, data[0]["values"], strict=True)
        for h in hs
    }
    assert transformed == family and len(family) == 42
    print("Edel transforms into A at half-gaps 1 1 1 1 2 2 2")
    baseline = {fingerprint(sites(t)) for t in templates()}
    assert len(baseline) == 54
    baseline.add(fingerprint(edel))
    print("Distinct reference fingerprints", len(baseline))
    for i, record in enumerate(data):
        points = [
            (1, *base, int(h))
            for base, hs in zip(SITES, record["values"], strict=True)
            for h in hs
        ]
        assert len(set(points)) == len(points) == 42
        f = fingerprint(points)
        assert f not in baseline
        print(
            "Mask", i + 1, "separated from all", len(baseline), "previous fingerprints"
        )
        baseline.add(f)


if __name__ == "__main__":
    main()
