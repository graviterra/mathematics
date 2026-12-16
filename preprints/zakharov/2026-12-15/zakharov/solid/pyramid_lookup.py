"""Witness indices for each oriented marginal in the existing face table."""

import sys
from itertools import product
from pathlib import Path
from re import findall

out = Path(sys.argv[1])
raw = [
    list(map(int, findall(r"\d+", l.split(":=")[1])))
    for l in (out / "GeoFaceInput.lean").read_text().splitlines()
    if l.startswith("def raw")
]
where = {v: j for j, row in enumerate(raw) for v in row}
levels = [
    (4, 4, 1, 1),
    (4, 4, 1, 2),
    (4, 4, 0, 2),
    (4, 3, 1, 2),
    (4, 2, 2, 2),
    (3, 4, 1, 2),
    (3, 3, 2, 2),
    (2, 4, 2, 2),
]


def witnesses(u, a, b, c):
    e, f, g, h = u
    d = 19 - sum(u) - a - b - c
    if not 0 <= d <= 4:
        return []
    start = [d, g, 0, 0, c, f, h, b, e, a]
    loc = []
    for cur in (start, [0, 0, g, d, h, f, c, e, b, a]):
        for _ in range(3):
            v = sum(x * 5**i for i, x in enumerate(cur))
            if v not in where:
                return []
            loc.append(where[v])
            cur = [cur[j] for j in (3, 6, 8, 9, 2, 5, 7, 1, 4, 0)]
    return loc


def show(x):
    return str(x).replace(" ", "")


print("def indices : Fin 8 → List (List ℕ) := ![")
print(
    ",\n".join(
        "  ["
        + ",".join(
            show(witnesses(u, a, b, c))
            for a, b, c in product(range(1, 5), range(5), range(5))
        )
        + "]"
        for u in levels
    )
    + "]"
)
