"""Rank three after projecting a set of private sites. See RANKDROP.md."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from isoreflect import POINTS, independent_sets, representatives, third


ZERO = (0,)*4


def kernel_cases(q):
    for k in POINTS:
        if k == ZERO or k > third(k, ZERO):
            continue
        ks = (k, third(k, ZERO))
        if any(tuple((a-b) % 3 for a, b in zip(x, y)) in ks for x, y in combinations(q, 2)):
            continue
        if any(tuple((a+b+c) % 3 for a, b, c in zip(x, y, z)) in ks
               for x, y, z in combinations(q, 3)):
            continue
        yield ks


def permitted(q, ks):
    n = len(q)
    arrows = []
    for s in range(n):
        forbidden = set()
        rest = set(range(n)) - {s}
        for quad in combinations_with_replacement(sorted(rest), 4):
            delta = tuple((sum(q[j][k] for j in quad) - q[s][k]) % 3 for k in range(4))
            if delta in ks:
                forbidden.update(combinations(quad, 2))
        choices = [set(t) for r in range(n) for t in combinations(sorted(rest), r)
                   if not any(i in t and j in t for i, j in forbidden)]
        arrows.append([a for a in choices if not any(a < b for b in choices)])
    return arrows


def maxima(q, arrows, real_mid=None):
    pairs = list(combinations(range(len(q)), 2))
    if real_mid is not None:
        line = {0, 1, 5}
        assert third(q[0], q[1]) == q[5]
        outer = line - {real_mid}
        pairs = [(i, j) for i, j in pairs if (i not in outer and j not in outer)
                 or ({i, j} <= line and real_mid in (i, j))]
    e = max(sum(j in d[i] and i in d[j] for i, j in pairs) for d in product(*arrows))
    return e, sum(max(map(len, t)) for t in arrows)


def inside_bound(q, ks):
    def rep(x):
        return min([x]+[tuple((a+b) % 3 for a, b in zip(x, k)) for k in ks])
    base = list(map(rep, q))
    assert len(set(base)) == len(q)
    allowed = sorted(set(map(rep, POINTS)) - {rep(third(x, y)) for x in base for y in base})
    adj = [sum(1 << i for i, y in enumerate(allowed) if rep(third(x, y)) in base)
           for x in allowed]
    return next(independent_sets(adj, 0)).bit_count()


def main():
    for name, q in representatives():
        c = Counter()
        line = Counter()
        for ks in kernel_cases(q):
            arrows = permitted(q, ks)
            e, directed = maxima(q, arrows)
            c[e, directed, inside_bound(q, ks)] += 1
            if name == "--":
                for mid in (0, 1, 5):
                    line[maxima(q, arrows, mid)[0]] += 1
        print(name, sorted(c.items()))
        if line:
            print("real line", sorted(line.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    main()
