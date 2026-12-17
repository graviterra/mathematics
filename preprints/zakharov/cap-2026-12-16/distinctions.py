"""Check the six affine classes of the eight layouts using only the standard library."""

from collections import Counter
from itertools import permutations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

rows = Path(__file__).with_name("layouts.txt").read_text().splitlines()
assert len(rows) == 8 * 42
points = [tuple(map(int, line.split())) for line in rows]
assert all(len(p) == 5 and max(map(abs, p)) <= 1 for p in points)
blocks = [points[i : i + 42] for i in range(0, len(rows), 42)]
keys = []
for block in blocks:
    assert len(set(block)) == 42
    vectors = Counter(
        tuple(x - y for x, y in zip(p, q)) for p, q in permutations(block, 2)
    )
    exactly_three = sum(n == 3 for n in vectors.values())
    adjacent = sum(n for v, n in vectors.items() if sum(x * x for x in v) == 1) // 2
    keys.append((exactly_three, adjacent))
assert len(set(keys)) == 8
assert [a for a, b in keys] == [126, 62, 60, 12, 126, 62, 56, 8]
for i in (0, 1):
    assert [(x, -y - z, y, t, h) for x, y, z, t, h in blocks[i + 4]] == blocks[i]
print("Displacements occurring three times and unit-distance pairs", keys)
