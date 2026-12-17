"""Exact secant and extension tests for affine caps in four dimensions over F_3."""

from collections import Counter
from itertools import combinations, permutations, product


SPACE = list(product(range(3), repeat=3))
FRAME = (0, 9, 3, 1)
FULL = (1 << 27) - 1


def index(v):
    x, y, z = v
    return 9*(x % 3) + 3*(y % 3) + z % 3


THIRD = [[index(-a-b for a, b in zip(v, w)) for w in SPACE] for v in SPACE]
SHIFT = [[index(b-a for a, b in zip(v, w)) for w in SPACE] for v in SPACE]
LAST = [[27*((-(a//27) - b//27) % 3) + THIRD[a % 27][b % 27]
         for b in range(81)] for a in range(81)]


def indices(mask):
    while mask:
        bit = mask & -mask
        mask -= bit
        yield bit.bit_length() - 1


def slices(k, selected=0, free=FULL):
    """Append k sites in increasing order, excluding every completed line."""
    if k == 0:
        yield selected
        return
    while free.bit_count() >= k:
        bit = free & -free
        free -= bit
        row = THIRD[bit.bit_length() - 1]
        options = free
        for i in indices(selected):
            options &= ~(1 << row[i])
        yield from slices(k-1, selected | bit, options)


def frame_maps(mask):
    """All invertible affine maps from the standard frame to corners of mask."""
    for f in permutations(indices(mask), 4):
        t = SPACE[f[0]]
        m = tuple(SPACE[SHIFT[f[0]][j]] for j in f[1:])
        u, v, w = m
        det = sum(u[i]*(v[i-2]*w[i-1] - v[i-1]*w[i-2]) for i in range(3))
        if det % 3 == 0:
            continue
        perm = tuple(index(t[i]+x*u[i]+y*v[i]+z*w[i] for i in range(3))
                     for x, y, z in SPACE)
        assert len(set(perm)) == 27 and tuple(perm[j] for j in FRAME) == f
        yield perm


def first_slices(k, pool):
    pending = {m for m in pool[k] if all(m >> j & 1 for j in FRAME)}
    while pending:
        a = min(pending)
        stabilizer = []
        for perm in frame_maps(a):
            inverse_image = sum(1 << j for j, v in enumerate(perm) if a >> v & 1)
            pending.discard(inverse_image)
            if inverse_image == a:
                stabilizer.append(perm)
        assert stabilizer and a not in pending
        yield a, stabilizer


def second_slices(k, pool, stabilizer):
    pending = set(pool[k])
    for b in sorted(pool[k]):
        if b not in pending:
            continue
        pts = list(indices(b))
        for p in stabilizer:
            for x in pts:
                translate = SHIFT[p[x]]
                pending.discard(sum(1 << translate[p[y]] for y in pts))
        assert b not in pending
        yield b
    assert not pending


def attachment(points):
    """Test the secant bounds and the forbidden packing of two-edge paths."""
    secants = [[] for _ in range(81)]
    for a, b in combinations(points, 2):
        secants[LAST[a][b]].append((a, b))
    assert all(not secants[x] for x in points)
    degree = [len(v) for v in secants]
    if len(points) == 20:
        assert all(degree[i] >= 3 for i in range(81) if i not in points)
        return False
    ones = [i for i, d in enumerate(degree) if d == 1]
    if len(points) == 19:
        assert not ones
        return False
    assert len(points) == 18
    if len(ones) < 6:
        return False
    edges = [set(secants[i][0]) for i in ones]
    paths = [e | f for e, f in combinations(edges, 2) if e & f]
    return any(len(p | q | r) == 9 for p, q, r in combinations(paths, 3))


def main():
    if not __debug__:
        raise RuntimeError("Run without -O for exact checks")
    assert not any(slices(10))
    pool = {k: list(slices(k-1, 1, FULL ^ 1)) for k in range(5, 10)}
    tests = Counter()
    for a in (8, 9):
        first = list(first_slices(a, pool))
        print("First slice", a, "representatives", len(first))
        for A, group in first:
            block = [sum(1 << THIRD[i][j] for i in indices(A)) for j in range(27)]
            for b in range(5, a+1):
                for B in second_slices(b, pool, group):
                    free = FULL
                    for j in indices(B):
                        free &= ~block[j]
                    for m in (18, 19, 20, 21):
                        c = m-a-b
                        if c > b:
                            continue
                        for C in slices(c, 0, free):
                            points = tuple(indices(A | (B << 27) | (C << 54)))
                            assert len(points) == m and m < 21
                            assert not attachment(points)
                            tests[m, a] += 1
    assert tests == {(18, 8): 191, (18, 9): 27, (19, 8): 6, (19, 9): 3,
                     (20, 8): 1, (20, 9): 1}
    for m in (18, 19, 20, 21):
        print("Cap size", m, "slice cases tested", tests[m, 8], tests[m, 9])
    print("No forbidden extensions")


if __name__ == "__main__":
    main()
