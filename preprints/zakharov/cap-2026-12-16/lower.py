"""Read the 14 columns of TernaryWitness.lean for each of the three z values."""

from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

X = [-1, -1, 1, 1, 0, 0, -1, -1, 1, 1, 0, 0, 0, 0]
Y = [-1, 1, -1, 1, 0, 0, 0, 0, 0, 0, -1, -1, 1, 1]
H = [0, 0, 0, 0, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
points = [
    (X[j], Y[j], z, int(j >= 6) - int(z == 0), H[j])
    for z, j in product((-1, 0, 1), range(14))
]
assert len(set(points)) == 42
assert all(any(sum(c) % 3 for c in zip(*t)) for t in combinations(points, 3))
assert (
    len({tuple((-a - b) % 3 for a, b in zip(p, q)) for p in points for q in points})
    == 243
)
print("All 201 extensions create a triple")
print(
    "Lower example: 42 distinct points, no zero sum modulo three among 11,480 triples"
)
