"""Reconstruct all 19 and 20 point ternary four-dimensional unit sets."""

import json
from collections import Counter
from functools import cache
from itertools import combinations, islice, permutations, product
from math import gcd, prod

import numpy as np

from diagonal import GRID, circuits, det, mask, sieve, slices
from half import normals

BOX = list(product((-1, 0, 1), repeat=4))
W = np.array(BOX, dtype=np.int64)
CIRCUITS = [s for s, _ in circuits()]


def bit_indices(n):
    while n:
        b = n & -n
        yield b.bit_length() - 1
        n ^= b


def orbit_maps(grid, rank):
    for p in permutations(range(rank)):
        for s in product((-1, 1), repeat=rank):
            yield [grid.index(tuple(v[i] * s[i] for i in p)) for v in grid]


def orbit(m, maps):
    indices = list(bit_indices(m))
    return {sum(1 << g[i] for i in indices) for g in maps}


@cache
def misses_zero(support):
    """Compare the indices of the projected and augmented column lattices."""
    points = [GRID[i] for i in bit_indices(support)]
    for r in (3, 2, 1):
        for axes in combinations(range(3), r):
            a = [[p[j] for j in axes] for p in points]
            g = gcd(*(det(list(sub)) for sub in combinations(a, r)))
            if g:
                d = gcd(
                    *(det([x + [1] for x in sub]) for sub in combinations(a, r + 1))
                )
                assert d and d % g == 0
                return d != g
    raise AssertionError("Positive circuit support of at least two points")


def center_ok(m):
    support = 0
    for t in CIRCUITS:
        if m & t == t:
            support |= t
    return support.bit_count() <= 1 or misses_zero(support)


def unit3(m):
    if not center_ok(m):
        return False
    for i, k in product(range(3), (-1, 1)):
        face = mask(j - k * 3 ** (2 - i) for j in bit_indices(m) if GRID[j][i] == k)
        if not center_ok(face):
            return False
    return True


def three():
    valid = sieve()
    maps = list(orbit_maps(GRID, 3))
    seen = set()
    for j in np.flatnonzero(valid):
        m = int(j)
        if m in seen:
            continue
        group = orbit(m, maps)
        seen.update(group)
        if not unit3(m):
            valid[list(group)] = False
    masks = np.flatnonzero(valid).astype(np.int32)
    counts = Counter(int(x).bit_count() for x in masks)
    assert len(masks) == 269269 and counts[9] == 186 and max(counts) == 9
    print("Three-dimensional counts", sorted(counts.items()), flush=True)
    return valid, masks


def layers(region, masks, sizes):
    rows = {}
    for i, part in enumerate(region.reshape(3, 27)):
        forbidden = mask(np.flatnonzero(~part).tolist())
        ok = (masks & forbidden) == 0
        for k in range(1, 10):
            rows[i, k] = masks[ok & (sizes == k)]
    for a, b in product(range(1, 10), repeat=2):
        c = 19 - a - b
        if 1 <= c <= 9:
            t = rows[0, a], rows[1, b], rows[2, c]
            if all(map(len, t)):
                yield t


def compatible(t, valid):
    """Join two layer indices at a time, keeping bitsets of possible third layers."""
    i, j, k = sorted(range(3), key=lambda u: -len(t[u]))
    x, y, z = map(slices, [t[i], t[j], t[k]])
    left, right = np.indices((len(t[j]), len(t[k])), dtype=np.int32).reshape(2, -1)
    tests = [(r, r, r) for r in range(9)]
    for axis in range(3):
        triple = tuple(range(3 * axis, 3 * axis + 3))
        tests.extend([triple, triple[::-1]])
    choices = []
    for s in tests:
        merged = y[s[j], left] << (9 * j) | z[s[k], right] << (9 * k)
        pat, ids = np.unique(merged, return_inverse=True)
        single, inv = np.unique(x[s[i]], return_inverse=True)
        match = valid[pat[:, None] | (single << (9 * i))]
        keep = match.any(axis=1)[ids]
        if not keep.any():
            return
        if not keep.all():
            left, right, ids = left[keep], right[keep], ids[keep]
            choices = [(g, u[keep]) for g, u in choices]
        packed = np.packbits(match[:, inv], axis=1, bitorder="little")
        choices.append(
            (
                np.array(
                    [int.from_bytes(row.tobytes(), "little") for row in packed],
                    dtype=object,
                ),
                ids,
            )
        )
    choices.sort(key=lambda pair: sum(q.bit_count() for q in pair[0]) // len(pair[0]))
    # Limit the number of simultaneously materialized bits.
    block = max(300, 100_000_000 // len(t[i]))
    for offset in range(0, len(left), block):
        pos = np.arange(offset, min(offset + block, len(left)))
        possible = None
        for values, table in choices:
            candidates = values[table[pos]]
            possible = candidates if possible is None else possible & candidates
            if not len(possible):
                break
            if np.count_nonzero(possible) * 4 < len(possible) * 3:
                kept = np.flatnonzero(possible)
                pos, possible = pos[kept], possible[kept]
        for h in np.flatnonzero(possible):
            r = pos[h]
            q = int(t[j][left[r]]) << (27 * j) | int(t[k][right[r]]) << (27 * k)
            for g in bit_indices(possible[h]):
                yield q | (int(t[i][g]) << (27 * i))


def transverse(batch, valid):
    """Check every ternary-normal hyperplane by deleting a nonzero coordinate."""
    sets = np.array([[(p >> j) & 1 for j in range(81)] for p in batch], dtype=np.int32)
    ids = np.arange(len(batch))
    for w in sorted(W[:40], key=lambda w: sum(abs(w)), reverse=True):
        levels = W @ w
        drop = np.argmax(abs(w))
        code = 1 << ((np.delete(W, drop, axis=1) + 1) @ [9, 3, 1])
        for h in sorted(set(levels), key=abs):
            sel = levels == h
            if sel.sum() < 3:
                continue
            keep = valid[sets[:, sel] @ code[sel]]
            if not keep.all():
                ids, sets = ids[keep], sets[keep]
            if not len(ids):
                return []
    return [batch[i] for i in ids]


def regions():
    for w in sorted(normals(BOX)):
        yield "".join(map(str, w)), W @ np.roll(w, 1) >= 0
    for r in (3, 4):
        for value in (0, 1):
            yield f"parity {r} target {value}", W[:, -r:].sum(axis=1) % 2 == value
    for value in (0, 1):
        yield f"mod 3 target {value}", W.sum(axis=1) % 3 == value


def extend(sets):
    """Every deletion of a larger configuration must be present in the list."""
    return {
        p | (1 << j)
        for p in sets
        for j in range(p.bit_length(), 81)
        if all((p ^ (1 << i)) | (1 << j) in sets for i in bit_indices(p))
    }


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    valid, masks = three()
    sizes = np.array([int(x).bit_count() for x in masks])
    seen = set()
    reps = []
    maps = list(orbit_maps(BOX, 4))
    for name, region in regions():
        triples = joins = count = 0
        for t in layers(region, masks, sizes):
            triples += prod(map(len, t))
            pool = compatible(t, valid)
            while batch := list(islice(pool, 12000)):
                joins += len(batch)
                for p in transverse(batch, valid):
                    count += 1
                    if p not in seen:
                        group = orbit(p, maps)
                        reps.append(min(group))
                        seen.update(group)
        print(
            name,
            triples,
            "layer triples,",
            joins,
            "joined,",
            count,
            "final",
            flush=True,
        )
    assert len(seen) == 3536 and len(reps) == 24
    twenty = extend(seen)
    assert len(twenty) == 68 and not extend(twenty)
    upper = {min(orbit(p, maps)) for p in twenty}
    assert len(upper) == 3
    print("Size 19", len(seen), "sets in", len(reps), "orbits")
    print("Size 20", len(twenty), "sets in", len(upper), "orbits")
    print("No size 21 extension")
    records = {
        str(n): [hex(t) for t in sorted(data)] for n, data in ((19, reps), (20, upper))
    }
    print(json.dumps(records, indent=2))


if __name__ == "__main__":
    main()
