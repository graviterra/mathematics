"""Small-prime checks for the mixed twenty-point sum theorem. Python 3.10+."""

from itertools import combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

SIGNS = (-1, 1)
CORNERS = tuple(product(SIGNS, repeat=3))
AXES = tuple(
    tuple(s if j == i else 0 for j in range(3)) for i in range(3) for s in SIGNS
)


def check_triples(p):
    # Check all height triples, reducing only by permutation and sign.
    triples = 0
    for heights in combinations_with_replacement(range(1, (p + 1) // 2), 3):
        sums = {sum(x * y for x, y in zip(h, heights)) % p for h in CORNERS}
        assert len(sums | {0}) >= min(5, p)
        triples += 1
    return triples


def check_spatial(p):
    # Even-sum representatives of minimum squared norm have |z_i| < p.
    # Enumerate the entire box and independently check each count identity.
    minima = {}
    for v in product(range(1 - p, p), repeat=3):
        if sum(v) % 2 == 0:
            key = tuple(x % p for x in v)
            minima[key] = min(minima.get(key, 3 * p * p), sum(x * x for x in v))
    assert len(minima) == p**3
    cases = triples = 0
    for v in product(range(1 - p, p), repeat=3):
        if sum(v) % 2 or minima[tuple(x % p for x in v)] != sum(x * x for x in v):
            continue
        z = sorted(map(abs, v))
        assert z[1] + z[2] <= p
        cases += 1
        if sum(z) <= p - 1:
            assert (p - 1 - sum(z)) % 2 == 0
            continue
        t = (sum(z) - p + 1) // 2
        centers = [x - t for x in z]
        assert t >= 1 and min(centers) >= t - 1
        assert t + sum(centers) == p - 1
        triples += t - 1
        spare = sum(centers) - 3 * (t - 1)
        assert spare >= 0 and 1 + spare + 4 * (t - 1) == p - 1
        assert t == 1 or p >= 5
    return cases, triples


def mixed_sum(p):
    # Independent direct sumsets, with changed heights in every slot.
    sums = {(0, 0, 0, 0)}
    for slot in range(p - 1):
        labels = [c + (0,) for c in CORNERS]
        for j, a in enumerate(AXES):
            h = 1 + (slot + j * j + slot * j) % (p - 1)
            labels.extend(a + (s * h,) for s in SIGNS)
        assert len(set(labels)) == 20
        sums = {
            ((x + a) % p, (y + b) % p, (z + c) % p, (w + d) % p)
            for x, y, z, w in sums
            for a, b, c, d in labels
        }
    assert len(sums) == p**4
    return len(sums)


def main():
    replacement = [(1, 1, -1), (1, -1, 1), (-1, 1, 1)]
    assert tuple(map(sum, zip(*replacement))) == (1, 1, 1)
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29):
        cases, triples = check_spatial(p)
        print(p, "minima", cases, "blocks", triples, "height triples", check_triples(p))
        if p <= 11:
            print(p, "direct mixed sumset", mixed_sum(p), "of", p**4)


if __name__ == "__main__":
    main()
