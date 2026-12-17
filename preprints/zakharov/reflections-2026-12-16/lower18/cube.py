"""Cross intersection of triples with rigid one- and two-position caps.

Standalone exact enumeration for the middle-cube proof in CUBE.md.
"""
from collections import Counter
from itertools import combinations, permutations, product


def partitions(n):
    """Canonical encodings, ordered by each part's first appearance."""
    if n == 0:
        yield ()
        return
    for prefix in partitions(n - 1):
        for value in range(max(prefix, default=-1) + 2):
            yield prefix + (value,)


def canonical(values):
    ids = {}
    return tuple(ids.setdefault(value, len(ids)) for value in values)


def first_layer(n):
    parts = [col for col in partitions(n) if max(Counter(col).values()) <= 4]
    index = {col: i for i, col in enumerate(parts)}
    actions = [tuple(index[canonical(col[p] for p in perm)] for col in parts)
               for perm in permutations(range(n))]
    for i, x in enumerate(parts):
        if any(f[i] < i for f in actions):
            continue
        for j, y in enumerate(parts[i:], i):
            if max(Counter(zip(x, y)).values()) > 2:
                continue
            if any(tuple(sorted((f[i], f[j]))) < (i, j) for f in actions):
                continue
            for k, z in enumerate(parts[j:], j):
                a = list(zip(x, y, z))
                if len(set(a)) != n:
                    continue
                if max(Counter(zip(x, z)).values()) > 2:
                    continue
                if max(Counter(zip(y, z)).values()) > 2:
                    continue
                if any(tuple(sorted((f[i], f[j], f[k]))) < (i, j, k) for f in actions):
                    continue
                yield a


def opposite_layer(a):
    """All allowable signatures. −1 is a value absent in that coordinate of A."""
    return [v for v in product(*(set(col) | {-1} for col in zip(*a)))
            if all(any(i == j for i, j in zip(row, v)) for row in a)]


def search(patterns, need):
    """Enumerate multisets, ignoring restrictions at unspecified coordinates."""
    slots = [v for v in patterns for _ in range(2 ** v.count(-1))]
    occ = Counter()

    def visit(start, count):
        if not count:
            return 1
        total = 0
        for i in range(start, len(slots) - count + 1):
            v = slots[i]
            if i > start and slots[i-1] == v:
                continue
            levels = [(j, a) for j, a in enumerate(v) if a >= 0]
            lines = [(j, *u) for j, u in enumerate(combinations(v, 2)) if -1 not in u]
            if any(occ[key] >= 4 for key in levels) or any(occ[key] >= 2 for key in lines):
                continue
            occ.update(levels + lines)
            total += visit(i + 1, count - 1)
            occ.subtract(levels + lines)
        return total

    return visit(0, need)


def main():
    for n in (4, 5, 6):
        count = possible = hits = 0
        for a in first_layer(n):
            count += 1
            c = opposite_layer(a)
            if sum(2 ** v.count(-1) for v in c) >= 13 - n:
                possible += 1
                hits += search(c, 13 - n)
        print(n, 13-n, count, possible, hits)
        if (count, possible, hits) != {4:(50,28,0), 5:(256,56,0), 6:(2065,112,0)}[n]:
            raise RuntimeError("Unexpected table counts")


if __name__ == '__main__':
    main()
