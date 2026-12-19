"""Exact finite replay for the nonlinear eight-outcome calculations. Python 3.10+."""
from collections import Counter
from itertools import combinations, permutations

# Truth tables, lowest bit first. Choose the representative vanishing at point 0.
X, Y, Z = 0xAA, 0xCC, 0xF0
ONES = 0xFF


def bit_at(h, a):
    return h >> a & 1


def cells(*bits):
    blocks = {}
    for a in range(8):
        key = tuple(bit_at(h, a) for h in bits)
        blocks[key] = blocks.get(key, 0) | (1 << a)
    return frozenset(blocks.values())


def multiply(a, b):
    """Product in the polynomial quotient by z^6 + z + 1."""
    product = 0
    while b:
        if b & 1:
            product ^= a
        b >>= 1
        a <<= 1
        if a & 64:
            a ^= 67
    return product


def moore(h):
    # The six coefficients at points 1..6 determine point 7 by even weight.
    a = (h >> 1) & 63
    b = multiply(a, a)
    c = multiply(b, b)
    return tuple(sum(multiply(1 << i, v) << (6 * j)
                     for j, v in enumerate((a, b, c))) for i in range(6))


def rank(*spaces):
    pivots = {}
    for space in spaces:
        for v in space:
            while v:
                i = v.bit_length()
                if i not in pivots:
                    pivots[i] = v
                    break
                v ^= pivots[i]
    return len(pivots)


def tests():
    """The six projection rows in the proof, with fixed choices of m."""
    rows = [(X, Y, Z), (X, Z, Y), (Y, Z, X), (X, Y ^ Z, Y),
            (Y, X ^ Z, X), (Z, X ^ Y, X)]
    for p, q, r in rows:
        assert len(cells(p, q, r)) == 8
        f = r ^ (p & q)
        for s, m in ((q, p), (p, q), (p ^ q, p)):
            for c in (0, m):
                for t in (0, m):
                    yield frozenset((cells(s, f ^ c), cells(s, r ^ t)))


def span(a, b, c):
    return [0, a, b, a ^ b, c, c ^ a, c ^ b, c ^ a ^ b]


def charts(bits):
    left = span(X, Y, Z)
    right = span((Y & Z) ^ X, (X & Z) ^ X ^ Y, (X & Y) ^ X ^ Y ^ Z)
    even = {a ^ b for a in left for b in right}
    assert len(even) == 64 and all(h.bit_count() % 2 == 0 for h in even)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            assert ((a ^ b) in bits) == (bool(i or j) and (i & j).bit_count() % 2 == 0)
    majority = (X & Y) ^ (X & Z) ^ (Y & Z)
    assert len(cells(X ^ Y, X ^ Z, majority)) == 8


def orbit(pair):
    counts = Counter()
    for perm in permutations(range(8)):
        def image(matching):
            return frozenset(sum(1 << perm[i] for i in range(8) if bit_at(edge, i))
                             for edge in matching)
        counts[frozenset(map(image, pair))] += 1
    return counts


def main():
    if not __debug__:
        raise SystemExit("Enable assertions to run the checks.")
    assert all(len({multiply(a, b) for b in range(64)}) == 64 for a in range(1, 64))
    bits = {h: moore(h) for h in range(0, 256, 2) if h.bit_count() == 4}
    charts(bits)
    assert len(bits) == 35
    planes = {}
    for a, b in combinations(bits, 2):
        assert rank(bits[a], bits[b]) == 12
        if a ^ b in bits:
            assert tuple(u ^ v for u, v in zip(bits[a], bits[b])) == bits[a ^ b]
            plane = bits[a] + bits[b]
            key = cells(a, b)
            assert len(key) == 4 and all(e.bit_count() == 2 for e in key)
            assert rank(plane, planes.setdefault(key, plane)) == 12
    frames = 0
    for a, b, c in combinations(bits, 3):
        if len(cells(a, b, c)) == 8:
            assert rank(bits[a], bits[b], bits[c]) == 18
            frames += 1
    assert (len(planes), frames) == (105, 840)
    for matching, plane in planes.items():
        for h in bits:
            coarser = all((h & e) in (0, e) for e in matching)
            assert rank(plane, bits[h]) == (12 if coarser else 18)
    neighbors = set()
    for a, b in combinations(planes, 2):
        assert rank(planes[a], planes[b]) == 18
        if len(a & b) == 2:
            neighbors.add(frozenset((a, b)))
    assert len(neighbors) == 630
    for h in bits:
        grid = [m for m in planes if all((e & h) in (0, e) for e in m)]
        assert len(grid) == 9
        assert Counter(len(m & n) for m, n in combinations(grid, 2)) == {0: 18, 2: 18}
    pairs = list(tests())
    assert len(pairs) == len(set(pairs)) == 72 and set(pairs) <= neighbors
    counts = orbit(pairs[0])
    assert counts.keys() == neighbors and set(counts.values()) == {64}
    print("GF(64) verified. Transverse charts and majority frame verified.")
    print("35 bits, 105 matchings, 840 unordered frames, 3675 bit-plane tests.")
    print("All 5460 distinct plane pairs intersect in binary dimension 6 of 18.")
    print(f"72 neighbor tests indexed ({len(set(pairs))} distinct). All 630 neighbors in one orbit.")


if __name__ == "__main__":
    main()
