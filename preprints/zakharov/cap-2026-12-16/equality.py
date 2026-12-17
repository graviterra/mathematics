"""Check every Hill deletion triple surviving the necessary three-flat tests."""

from itertools import groupby

import numpy as np

from interior import get, lines, test

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

rng = np.random.default_rng(541)
witnesses = {
    (793, 11, 24, 38): (3, 20, 27, 33, 38),
    (1512, 10, 16, 19): (20, 7, 22, 24, 38),
    (45875, 0, 2, 39): (2, 0, 10, 27, 37),
}
count = 0
frames = 0
remaining = []
with open("triples") as f:
    for idx, group in groupby(
        (list(map(int, l.split())) for l in f), key=lambda t: t[0]
    ):
        assert idx == frames
        frames += 1
        holes = np.array([t[1:] for t in group])
        assert (
            holes.shape[1] == 3
            and np.all((holes >= 0) & (holes < 45))
            and np.all(np.diff(holes, axis=1) > 0)
        )
        count += len(holes)
        remaining.extend(test(idx, holes, 16, rng))

assert frames == len(lines) == 46803 and count == 1135075
for i, holes, l, h in remaining:
    if (i, *holes) not in witnesses:
        assert not test(i, holes[None, :], 1000, rng)
for (i, a, b, c), (u, *v) in witnesses.items():
    X = np.delete(get(lines[i, :5]) - 1, [a, b, c], axis=0)
    assert u not in v and len(set(v)) == 4 and np.all(4 * X[u] == X[v].sum(axis=0))
print(frames, "Hill frames,", count, "deletion triples, zero unresolved")
