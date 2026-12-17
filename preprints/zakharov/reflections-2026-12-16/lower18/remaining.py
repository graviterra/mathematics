"""Exact projection count for the square-side overrun in DISTANT.md."""
from collections import Counter
from functools import cache
from itertools import combinations, product


TRIPLE = ((1, 1), (1, 2), (2, 1))
MIDDLE = [(0, 1), (1, 0), (0, 2), (2, 0)] + list(product((0, 1), repeat=2))


def allowed(p, z, f):
    if p >= 4:
        return (z, f) in TRIPLE
    if p == 3:
        return (z, f) in TRIPLE or z == f == 0
    if p == 2:
        return z == 1 or f == 1
    if p == 1:
        return z in (0, 1, 2) or f in (0, 1, 2)
    if min(z, f) < 0 or z+f > 4:
        return False
    return min(z, f) > 0 or 2-p < z+f < 4-2*p


@cache
def opposite_sites(x, u, v):
    return {(p, z, f) for p in range(-5, 4) for z, f in product(range(-2, 4), repeat=2)
            if allowed(x+p, u+z, v+f)}


def first_layers(n):
    for width in range(1, 9):
        grid = [(x, *s) for x in range(width+1) for s in TRIPLE]
        for a in combinations(grid, n):
            if a[0][0] != 0 or a[-1][0] != width:
                continue
            if max(Counter(t[1:] for t in a).values()) <= 2:
                yield a


def capacities(a):
    """Each high opposite site projects to zero. Low sites may use a wildcard."""
    small = set.intersection(*(opposite_sites(*t) for t in a))
    sizes = Counter((z, f) for _, z, f in small)
    sizes[0, 0] = 2
    if a[-1][0] == 1:
        # If one coordinate lies outside [-2,3], all sums have p = 1 or 2.
        # The opposite x is then 1, and the other coordinate is fixed by p = 2.
        for d, value in product((1, 2), range(-2, 4)):
            if all(t[d]+value in ((0, 1, 2) if t[0] == 0 else (1,)) for t in a):
                sizes[(value, None) if d == 1 else (None, value)] = 2
    return {site: min(k, 2) for site, k in sizes.items()}


def second_layers(sizes, m):
    sites = list(sizes)

    def visit(i, prefix, need):
        if need == 0:
            if (0, 0) in prefix:
                yield prefix
            return
        if 2*(len(sites)-i) < need:
            return
        v = sites[i]
        for count in range(min(sizes[v], need)+1):
            yield from visit(i+1, prefix+[v]*count, need-count)
    yield from visit(0, [], m)


def check(a, b):
    """Only the three directions Z, F, Z+F are used in these tests."""
    for u, v in ((1, 0), (0, 1), (1, 1)):
        def levels(sites):
            return Counter(u*(i or 0)+v*(j or 0) for i, j in sites
                           if (not u or i is not None) and (not v or j is not None))

        left = levels(t[1:] for t in a)
        middle = levels(MIDDLE)
        right = levels(b)
        if max(right.values(), default=0) > 4:
            return False
        if sum(right.values()) == 9 and sum(i*k for i, k in right.items()) % 3:
            return False
        for i, r in left.items():
            for j, s in right.items():
                t = 0 if (i+j) % 2 else middle[(i+j)//2]
                if r+t+s > 9 or r+t+s == 9 and (t+2*s) % 3:
                    return False
    return True


def main():
    for n in (4, 5, 6):
        m = 13-n
        layers = enough = pairs = survivors = 0
        for a in first_layers(n):
            layers += 1
            sizes = capacities(a)
            if sum(sizes.values()) < m:
                continue
            enough += 1
            for b in second_layers(sizes, m):
                pairs += 1
                if check(a, b):
                    survivors += 1
        print(n, m, layers, enough, pairs, survivors)
        if survivors:
            raise RuntimeError("Unexpected surviving projections")


if __name__ == "__main__":
    main()
