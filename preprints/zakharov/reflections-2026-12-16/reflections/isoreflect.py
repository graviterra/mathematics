"""Finite exact independent-set calculation for one full-rank private face."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


POINTS = list(product(range(3), repeat=4))
BASIS = [(0,) * 4] + [tuple(int(i == j) for i in range(4)) for j in range(4)]


def third(x, y):
    return tuple((-a-b) % 3 for a, b in zip(x, y))


def representatives():
    yield "basis", BASIS
    for n in range(2, 6):
        for k in range(n+1):
            if (2*k-n) % 3 == 1:
                a = [1]*k + [-1]*(n-k) + [0]*(5-n)
                yield "+"*k + "-"*(n-k), BASIS + [tuple(i % 3 for i in a[1:])]


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


def graph(private):
    blocked = {third(a, b) for a in private for b in private}
    sites = [x for x in POINTS if x not in blocked]
    index = {x: i for i, x in enumerate(sites)}
    adj = [sum(1 << index[third(x, q)] for q in private if third(x, q) in index)
           for x in sites]
    for i, row in enumerate(adj):
        assert not (row >> i & 1)
        for j in range(len(sites)):
            assert (row >> j & 1) == (third(sites[i], sites[j]) in private)
    return sites, adj


def independent_sets(adj, slack):
    @lru_cache(maxsize=150000)
    def alpha(s):
        if not s:
            return 0
        min_degree = len(adj) + 1
        max_degree = -1
        for i in bits(s):
            neighbors = adj[i] & s
            degree = neighbors.bit_count()
            if degree <= 1:
                # There is a maximum containing this vertex by exchange.
                return 1 + alpha(s & ~((1 << i) | neighbors))
            if degree > max_degree:
                max_degree, v = degree, i
            if degree < min_degree:
                min_degree, w = degree, i
        if min_degree == 2:
            a, b = bits(adj[w] & s)
            # A maximum containing w, or one containing both its neighbors.
            take_w = 1 + alpha(s & ~((1 << w) | adj[w]))
            if adj[a] >> b & 1:
                return take_w
            return max(take_w, 2 + alpha(s & ~((1 << a) | (1 << b) | adj[a] | adj[b])))
        return max(1 + alpha(s & ~((1 << v) | adj[v])), alpha(s & ~(1 << v)))

    def collect(s, size, taken):
        if size == 0:
            yield taken
            return
        if alpha(s) < size:
            return
        i = max(bits(s), key=lambda j: (s & adj[j]).bit_count())
        s ^= 1 << i
        yield from collect(s & ~adj[i], size-1, taken | (1 << i))
        yield from collect(s, size, taken)

    full = (1 << len(adj)) - 1
    best = alpha(full)
    for k in range(best, best-slack-1, -1):
        yield from collect(full, k, 0)
    alpha.cache_clear()


def check(name, private):
    sites, adj = graph(private)
    inv = [sum(1 << POINTS.index(third(x, q)) for q in private) for x in sites]
    counts = Counter()
    extras = Counter()
    for mask in independent_sets(adj, int(name in ("basis", "--"))):
        n = mask.bit_count()
        forbidden = 0
        for i in bits(mask):
            assert not (adj[i] & mask)
            forbidden |= inv[i]
        counts[n, 81-forbidden.bit_count()] += 1
        if n == 24 and name == "--":
            inside = [sites[i] for i in bits(mask)]
            free = {x for i, x in enumerate(POINTS) if not (forbidden >> i & 1)}
            more = free - {third(v, w) for v in inside for w in inside} - set(private)
            assert len(more) <= 1
            extended = private + list(more)
            lines = {frozenset((a, b, third(a, b))) for a, b in combinations(extended, 2)
                     if third(a, b) in extended}
            assert len(lines) == 1 + len(more)
            assert len(set.union(set(), *lines)) == 3*len(lines)
            free2 = set(POINTS) - {third(v, q) for v in inside for q in extended}
            assert (set(inside) | set(extended)) <= free2
            if more:
                assert (set(inside) | set(extended)) == free2
            extras[len(more)] += 1
    print(name, "graph", len(sites), "alpha", max(n for n, _ in counts),
          "histogram", sorted(counts.items()))
    if extras:
        print("admissible extra points at 24", sorted(extras.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for label, q in representatives():
        check(label, q)
