"""Verify the eight layout transformations, then test both center schedules."""

from itertools import product
from pathlib import Path


def verify_layouts() -> None:
    """Use doubled transverse coordinates, so every equality is integral."""
    raw = (Path(__file__).resolve().parent / "layouts.txt").read_text().splitlines()
    rows = [tuple(map(int, line.split())) for line in raw if line.strip()]
    assert len(rows) == 8 * 42 and all(len(row) == 5 for row in rows)
    blocks = [rows[i:i + 42] for i in range(0, len(rows), 42)]
    for j in range(2):
        assert blocks[4 + j] == [(x, z, -y-z, t, h) for x, y, z, t, h in blocks[j]]

    units = [(2, 0, 0), (0, 2, 0), (0, 0, 2)]
    for k in (0, 1, 2, 3, 6, 7):
        scale = (2, 2, 2) if k < 2 else (2, 2, 1) if k < 4 else (1, 1, 1)
        axes = [
            tuple((s * scale[i] if j == i else 0) for j in range(3))
            for i in range(3) for s in (-1, 1)
        ]
        centers = [
            (a+2, b-1, c-1) if k % 2 == 0 else (2-2*a, 2-2*b, 2-2*c)
            for a, b, c in units
        ]
        template = set(product(axes, centers)) | set(product(product((-1, 1), repeat=3), units))
        actual = set()
        for x, y, z, t, h in blocks[k]:
            space = (x+y, x-y, x+y+2*z if k < 2 else z) if k < 4 else (x, y, z)
            height = (2-2*t, t-h, t+h) if k % 2 == 0 else (2+2*t+2*h, -2*t, -2*h)
            actual.add((space, height))
        assert actual == template and len(actual) == 42
    print("Eight layouts verified, including both unimodular identifications")


def schedules(p: int) -> None:
    """Independent small-modulus checks of the algebra in SATURATION.md."""
    for a in (1, 2):
        for n in range(p):
            m = p - 1 - n
            sums = {(a*(2*i-n) + 2*j-m) % p for i in range(n+1) for j in range(m+1)}
            assert len(sums) == p

    for u, v in product(range(p), repeat=2):
        w = (-1 - u - v) % p
        if u + v + w == p - 1:
            continue
        assert u + v + w == 2*p - 1
        v, w = max(v, w), min(v, w)
        e, o = 2*(p-v), max(1, p-2*w)
        assert e % 2 == 0 and o % 2 == 1 and 0 < e < p and 0 < o < p and e+o <= p
        for n in (e, o):
            half = n * ((p + 1) // 2)
            assert (u-n) % p + (v+half) % p + (w+half) % p == p-1
        x, y, z = sorted((u, v, w), reverse=True)
        a, b = p-x, p-y
        options = ((a, 0), (a+1, 0)) if b >= 2 else ((1, 0), (p-1, 2))
        assert sum(n for n, _ in options) <= p
        assert {n % 2 for n, _ in options} == {0, 1}
        for n, j in options:
            residuals = [(s + (n if i == j else -n)) % p for i, s in enumerate((x, y, z))]
            assert 0 < n < p and sum(residuals) == p-1-n


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    verify_layouts()
    for modulus in range(3, 64, 2):
        schedules(modulus)
    print("Spatial coverage and both transverse schedules checked for odd moduli 3 through 63")
