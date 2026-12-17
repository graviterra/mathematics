"""No 43-point ternary unit configuration has two transverse twenty-point layers."""

from itertools import combinations, permutations, product

import numpy as np

V = np.array(list(product((-1, 0, 1), repeat=5)), dtype=np.int32)
G = V[:81, 1:]


def templates():
    # Constant and tilted odd-three types, then one odd-four representative.
    a = G[np.array([(sum(abs(v[:3])), abs(v[3])) in ((3, 0), (1, 1)) for v in G])]
    b = a.copy()
    b[:, 3] = (a[:, 3] * (1 + abs(a[:, 2])) + a[:, 0] + a[:, 1]) // 2
    c = np.array([t for j, t in enumerate(G) if 796456633957368972978730 >> j & 1])
    return a, b, c


def orbit(mat):
    for p in permutations(range(mat.shape[1])):
        for signs in product((-1, 1), repeat=len(p)):
            yield tuple(sorted(map(tuple, mat[:, p] * signs)))


def representatives():
    all_layers = {v for mat in templates() for v in orbit(mat)}
    by_six = {tuple(q[1:] for q in layer if q[0] == 1): layer for layer in all_layers}
    assert len(by_six) == len(all_layers) == 68
    while by_six:
        six = min(by_six)
        layer = by_six[six]
        for q in orbit(np.array(six)):
            by_six.pop(q, None)
        yield np.array(layer)


def obstruction(indices):
    # Base five is injective for all differences of two sums of two ternary sites.
    words = CODES[0, indices]
    twice = set(2*words)
    if any(a+b in twice for a, b in combinations(words, 2)):
        return True
    for row in CODES[:, indices]:
        sites = set(map(int, row)) - {10**6}
        if any(x and -x in sites for x in sites) and any(
            -x-y in sites for x, y in combinations(sites, 2)
        ):
            return True
    return False


WEIGHTS = np.array([625, 125, 25, 5, 1])
CODES = np.array([V @ WEIGHTS] + [
    np.where(V[:, i] == t, V @ WEIGHTS - t*WEIGHTS[i], 10**6)
    for i, t in product(range(5), (-1, 0, 1))
])


def verify(layer, normals):
    six = layer[layer[:, 0] == 1, 1:]
    assert any(np.array_equal(x, -y) for x in six for y in six)
    first = np.column_stack((np.ones(20, dtype=int), layer))
    both = np.unique(np.vstack((first, first[:, [1, 0, 2, 3, 4]])), axis=0)
    assert len(both) == 34
    seed = list((both + 1) @ np.array([81, 27, 9, 3, 1]))
    viable = normals
    for p in both:
        viable = viable[viable @ p >= 0]
    remaining = [i for i in range(243) if max(V[i, :2]) <= 0 and not obstruction(seed+[i])]
    candidates = set()
    for flags in np.unique(viable @ V[remaining].T >= 0, axis=0):
        subset = frozenset(i for i, yes in zip(remaining, flags, strict=True) if yes)
        if len(subset) >= 9 and any(sum(V[i, :2]) < 0 for i in subset):
            candidates.add(subset)
    tested = 0
    for group in candidates:
        if any(group < other for other in candidates):
            continue
        for add in combinations(sorted(group), 9):
            if all(i//27 == 4 for i in add):
                continue
            tested += 1
            assert obstruction(seed + list(add)), (seed, add)
    print(len(viable), "forms,", len(candidates), "candidate masks,", tested, "tested")
    return tested


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    forms = np.indices((16, 33, 33, 33), dtype=np.int32).reshape(4, -1).T
    forms += (1, -16, -16, -16)
    normals = forms[:, [0, 0, 1, 2, 3]]
    layers = list(representatives())
    assert len(layers) == 7
    total = sum(verify(t, normals) for t in layers)
    assert total == 220
    print("Total tested", total, "and no survivors")


if __name__ == "__main__":
    main()
