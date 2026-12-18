"""Exact controls for signed frames and the dimension-four exterior model."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from sympy import Matrix

POINTS = tuple(range(1, 8))
TRIPLES = tuple(combinations(POINTS, 3))
FRAMES = tuple(t for t in TRIPLES if t[0] ^ t[1] ^ t[2])
LINES = tuple(t for t in TRIPLES if t not in FRAMES)
PAIRS = tuple(combinations(FRAMES, 2))


def bit(p, u):
    return (p & u).bit_count() % 2


def dual(frame):
    return tuple(next(u for u in POINTS if all(bit(p, u) == (p == j) for p in frame))
                 for j in frame)


V = dict(enumerate([(1, 0, 0, 0), (0, 1, 0, 0), (-1, 1, 0, 0),
                    (0, 0, 1, 0), (-1, 0, 1, 0), (0, -1, 1, 0), (0, 0, 0, 1)], 1))


def covectors(eta):
    result = {}
    for u in POINTS:
        a = tuple(bit(u, j) for j in (1, 2, 4))
        if sum(a) == 3:
            z = -eta[0]  # negative of the omitted vertex 0 covector
        elif sum(a) == 1:
            z = eta[1 + a.index(1)]
        else:
            z = 0
        result[u] = a + (z,)
    for i, u in product(POINTS, repeat=2):
        assert abs(sum(a*b for a, b in zip(V[i], result[u]))) == bit(i, u)
    return result


def model(name, vectors):
    def rank(t):
        return Matrix([vectors[i] for i in t]).rank()

    assert all(rank(f) == 3 for f in FRAMES)
    for t in LINES:
        for outsider in set(POINTS).difference(t):
            assert rank((*t, outsider)) == rank(t) + 1
    apex = [i for i in POINTS if rank(set(POINTS) - {i}) == 3]
    bad = [t for t in LINES if rank(t) == 3]
    print(name, 'rank-three omissions', apex, 'independent lines', bad)
    ranks = {s: rank(s) for n in range(4, 7) for s in combinations(POINTS, n)}
    return {(a, b): 2*(ranks[tuple(sorted(set(a + b)))]-3) for a, b in PAIRS}


def action(columns):
    i, j, k = columns
    return (0, i, j, i ^ j, k, i ^ k, j ^ k, i ^ j ^ k)


def relabel(frame, mapping):
    return tuple(sorted(mapping[i] for i in frame))


def averaged(costs, mappings):
    out = {}
    for pair in PAIRS:
        values = [costs[tuple(sorted(relabel(f, g) for f in pair))] for g in mappings]
        out[pair] = Fraction(sum(values), len(values))
    return out


def graph():
    edges = {f: set() for f in FRAMES}
    for f in FRAMES:
        for i, j in product(f, repeat=2):
            if i != j:
                edges[f].add(tuple(sorted((set(f) - {i}) | {i ^ j})))
    for f in FRAMES:
        seen, front, layers = set(), {f}, []
        while front:
            seen.update(front)
            layers.append(len(front))
            front = set.union(*(edges[v] for v in front)) - seen
        assert layers == [1, 6, 18, 3] and seen == set(FRAMES)
    print("frame distance layers", layers)
    return edges


def replay():
    if not __debug__:
        raise RuntimeError("Run without -O")
    assert len(FRAMES) == 28 and len(PAIRS) == 378
    triples = [f for f in product(POINTS, repeat=3) if tuple(sorted(f)) in FRAMES]
    gs = [action(f) for f in triples]
    hs = [action(dual(f)) for f in triples]
    assert len(set(gs)) == 168 and set(gs) == set(hs)
    assert all(bit(g[p], h[u]) == bit(p, u) for g, h in zip(gs, hs)
               for p in POINTS for u in POINTS)
    edges = graph()
    omissions = Counter(next(iter(set(POINTS) - set(a + b))) for a, b in PAIRS
                        if set(a).isdisjoint(b))
    print("omission counts", sorted(omissions.items()))
    assert omissions == {i: 6 for i in POINTS}
    for label, vectors, maps, target in (
        ("positive", V, gs, Fraction(12, 7)),
        ("original dual", covectors((1, 1, 1, 1)), hs, Fraction(2)),
        ("balanced dual", covectors((1, 1, -1, -1)), hs, Fraction(12, 7)),
    ):
        avg = averaged(model(label, vectors), maps)
        counts = Counter(avg.values())
        print(label, "over 378 comparisons", {str(k): v for k, v in sorted(counts.items())})
        assert max(avg.values()) == target
        assert {d for (a, b), d in avg.items() if set(a).isdisjoint(b)} == {target}
        adjacent = {d for (a, b), d in avg.items() if b in edges[a]}
        assert adjacent == ({Fraction(2)} if target == 2 else {Fraction(6, 7)})
        print(label, "adjacent cost", str(next(iter(adjacent))), "maximum", str(target))


if __name__ == "__main__":
    replay()
