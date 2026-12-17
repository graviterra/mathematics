"""Direct check of the 22-point construction over every face coloring."""
from collections import Counter
from itertools import product

from check_extension import parity_span, rank
from check_templates import AXES, CORNERS, T, heights


def check(colors):
    anchors = []
    for axis, color in zip(AXES, colors, strict=True):
        if color:
            u, v = T[color-1]
            x, y = 5*u-1, 5*v-1
        else:
            x, y = 2, 2
        assert [i for i in range(4) if (x, y) in heights(i)] == [color]
        anchors.append((x, y, *axis))
    kept = [pt for pt in CORNERS if pt[2] * pt[3] * pt[4] == 1 or pt[:2] == (0, 0)]
    assert len(kept) == 16
    core = kept + anchors
    assert len(set(core)) == 22
    assert len({pt[2:] for pt in kept}) == 8
    # Check the full set of pure even generators without reduction modulo two.
    for i in range(5):
        assert any(tuple(a+2*(k == i) for k, a in enumerate(pt)) in core for pt in kept)
    full = list(CORNERS) + [(*v, *q) for q, c in zip(AXES, colors, strict=True)
                            for v in heights(c)]
    assert len(set(full)) == 42 and set(core) < set(full)
    def span(pts):
        return parity_span([(1, *pt) for pt in pts])
    r = rank(tuple(zip(colors[::2], colors[1::2], strict=True)))
    assert span(core) == span(full) == 2**(2+r)
    if r == 2:
        assert min(pt[1] for pt in anchors) < 0
    return r


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    counts = Counter(check(c) for c in product(range(4), repeat=6))
    assert counts == {0: 16, 1: 720, 2: 3360}
    print("22-point cores tested:", sum(counts.values()))
    print("Ranks 0,1,2:", *(counts[i] for i in range(3)))
    print("All six anchors determine their own triangle in every coloring.")
    print("All rank-two cores have a strict lower transverse witness.")

