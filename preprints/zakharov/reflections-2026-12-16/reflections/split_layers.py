"""Check the nine possible expansion costs and the central line restriction."""
from collections import Counter
from itertools import combinations

from conflict_drop import kernel_cases
from isoreflect import POINTS, independent_sets, representatives, third


def chart(q, ks):
    def rep(x):
        return min([x] + [tuple((a+b) % 3 for a, b in zip(x, k)) for k in ks])

    group = sorted(set(map(rep, POINTS)))
    base = list(map(rep, q))
    assert len(group) == 27 and len(set(base)) == 6
    allowed = sorted(set(group) - {rep(third(x, y)) for x in base for y in base})
    graph = [sum(1 << i for i, y in enumerate(allowed) if rep(third(x, y)) in base)
             for x in allowed]
    fours = 0
    for mask in independent_sets(graph, 0):
        assert mask.bit_count() <= 4
        if mask.bit_count() == 4:
            four = [x for i, x in enumerate(allowed) if mask >> i & 1]
            assert any(rep(third(x, y)) in four for x, y in combinations(four, 2))
            fours += 1
    # The sign of the sumset is immaterial. Each row is -x-Q.
    rows = [sum(1 << group.index(rep(third(x, y))) for y in base) for x in group]
    return rows, fours


def expansion(rows):
    # A smaller mixed side has <=11 points by the five-point boundary.
    # Only unions of size <=21 are needed to prove all the reported minima.
    best = [0] + [27]*11

    def visit(mask, start, n):
        best[n] = min(best[n], mask.bit_count() - n)
        if n == 11:
            return
        for j in range(start, 27):
            new = mask | rows[j]
            if new.bit_count() <= 21:
                visit(new, j+1, n+1)

    # Normalize a member of the small side to 0 by translation.
    visit(rows[0], 1, 1)
    return best


def layer_table(cost):
    # Four oriented labels contain a collinear triple. Delete the smaller
    # mixed side and bound the remaining label by 27.
    for n in range(103, 113):
        ns = [b for b in range(1, 12) if cost[b] <= 112-n and 2*b+cost[b] <= 27]
        print(n, n-31, max(ns, default=0), n-31-max(ns) if ns else "-")


def main():
    counts = Counter()
    minima = [27]*12
    for name, q in representatives():
        if name == "basis":
            continue
        for ks in kernel_cases(q):
            rows, fours = chart(q, ks)
            counts[fours] += 1
            minima = list(map(min, minima, expansion(rows)))
    assert minima[1:] == [5, 6, 6, 8, 9, 9, 9, 9, 9, 9, 9]
    assert max(b+v for b, v in enumerate(minima)) <= 21
    print("central fours per kernel", sorted(counts.items()))
    print("minimum expansion for b = 1 through 11", minima[1:])
    print("N unsplit largest_minor split")
    layer_table(minima)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
