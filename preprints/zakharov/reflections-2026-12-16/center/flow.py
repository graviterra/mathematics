"""Binary restrictions and exact circulation coordinates for eleven ternary readings."""

from collections import Counter
from itertools import combinations, permutations, product

import numpy as np

Graph = tuple[tuple[int, int], ...]
G = [
    ((0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (3, 5), (4, 5)),
    ((0, 1), (0, 4), (1, 2), (1, 5), (2, 3), (3, 5), (4, 5)),
]
BASIS = (1, 2, 4, 8, 16)


def triangles(rows: tuple[int, ...]) -> list[tuple[int, int, int]]:
    """List each zero-sum triple once, in index order."""
    order = {x: i for i, x in enumerate(rows)}
    return [
        (x, y, x ^ y)
        for x, y in combinations(rows, 2)
        if order.get(x ^ y, -1) > order[y]
    ]


def rank_three_test(rows: tuple[int, ...]) -> bool:
    """No contraction by two rows can occupy all eight binary cosets."""
    for x, y in combinations(rows, 2):
        # A coset has four elements. Its minimum is a canonical identifier.
        if len({min(z, z ^ x, z ^ y, z ^ x ^ y) for z in rows}) == 8:
            return False
    return True


def graphs() -> Counter[Graph]:
    """Apply the necessary triangle and contraction tests to all basis extensions."""
    rest = tuple(v for v in range(1, 32) if v not in BASIS)
    counts = Counter()
    tried = 0
    for extra in combinations(rest, 6):
        tried += 1
        rows = BASIS + extra
        triples = triangles(rows)
        hits = Counter(x for triple in triples for x in triple)
        if max(hits.values(), default=0) > 2 or not rank_three_test(rows):
            continue
        assert len(triples) == 6 and sorted(hits[x] for x in rows) == [1] * 4 + [2] * 7
        graph = tuple(
            (i, j)
            for i, j in combinations(range(6), 2)
            if set(triples[i]).intersection(triples[j])
        )
        assert len(graph) == 7
        counts[graph] += 1
    assert (tried, sum(counts.values()), len(counts)) == (230230, 13650, 301)
    print(
        tried,
        "binary lists,",
        sum(counts.values()),
        "survivors,",
        len(counts),
        "labelled graphs",
    )
    return counts


def relabelings(g: Graph) -> set[Graph]:
    """All distinct edge sets under the 720 permutations of the six triangles."""
    return {
        tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in g))
        for p in permutations(range(6))
    }


def edges(g: Graph) -> Graph:
    """Attach each singly used reading to the ground vertex 6."""
    degree = Counter(i for e in g for i in e)
    assert sorted(degree.values()) == [2, 2, 2, 2, 3, 3]
    return g + tuple((i, 6) for i in range(6) if degree[i] == 2)


def component(start: int, links: Graph) -> set[int]:
    """Reachability in the undirected underlying graph."""
    reached = {start}
    while True:
        total = len(reached)
        for u, v in links:
            if u in reached or v in reached:
                reached.update((u, v))
        if len(reached) == total:
            return reached


def tree_order(g: Graph) -> tuple[Graph, Graph]:
    """Take the lexicographically first six edge indices forming a spanning tree."""
    all_edges = edges(g)
    for tree in combinations(all_edges, 6):
        if len(component(6, tree)) == 7:
            return tuple(e for e in all_edges if e not in tree), tree
    raise ValueError("Disconnected graph")


def matrix(g: Graph) -> np.ndarray:
    """Rows give the five free edge values followed by the six tree values."""
    free, tree = tree_order(g)
    result = np.zeros((11, 5), dtype=np.int64)
    result[:5] = np.eye(5, dtype=np.int64)
    for i, (u, v) in enumerate(tree, 5):
        side = component(u, tuple(e for e in tree if e != (u, v)))
        assert v not in side
        result[i] = [int(b in side) - int(a in side) for a, b in free]
    incidence = np.array(
        [[int(i == a) - int(i == b) for a, b in free + tree] for i in range(7)],
        dtype=np.int64,
    )
    assert not (incidence @ result).any()
    return result


def main() -> None:
    if not __debug__:
        raise RuntimeError("Assertions required")
    counts = graphs()
    images = [relabelings(g) for g in G]
    assert images[0].isdisjoint(images[1])
    assert set(counts) <= images[0] | images[1]
    cube = np.array(list(product((-1, 0, 1), repeat=5)), dtype=np.int64)
    for n, g in enumerate(G):
        assert len(component(0, g)) == 6
        hits = set(counts) & images[n]
        assert len(hits) == (151, 150)[n]
        print(
            "Graph",
            n + 1,
            len(hits),
            "labelled graphs,",
            sum(counts[t] for t in hits),
            "lists",
        )
        free, tree = tree_order(g)
        print("Free", free)
        print("Tree", tree)
        rows = matrix(g)
        print("Tree rows", rows[5:].tolist())
        print(
            "Ternary circulations", int(np.all(abs(cube @ rows.T) <= 1, axis=1).sum())
        )


if __name__ == "__main__":
    main()
