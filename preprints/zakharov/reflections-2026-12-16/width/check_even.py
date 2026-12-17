"""Projected prism profiles and a four-number count, using exact integers."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd


SQUARE = list(product((-1, 0, 1), repeat=2))


def direction(a, b):
    dx, dy = a[0]-b[0], a[1]-b[1]
    d = gcd(dx, dy)
    if not d:
        return (0,0)
    if dx < 0 or (dx == 0 and dy < 0):
        d = -d
    return dx//d, dy//d


def midpoint_code(a,b):
    return (a[0]+b[0], a[1]+b[1])


def profiles():
    pairs = {}
    for a,b in combinations_with_replacement(SQUARE, 2):
        key = midpoint_code(a,b), direction(a,b)
        if key in pairs:
            assert False
        pairs[key] = a,b
    directions = {d for _,d in pairs}
    lines = [[i for i,(u,v) in enumerate(SQUARE) if x*u+y*v == k]
             for x,y in ((0,1), (1,0), (1,1), (1,-1)) for k in (-1,0,1)
             if k == 0 or x*y == 0]
    out = set()
    for a,b,c in combinations_with_replacement(SQUARE,3):
        for d in directions:
            keys = [(midpoint_code(u,v),d) for u,v in ((a,b),(a,c),(b,c))]
            if all(key in pairs for key in keys):
                heights = [a,b,c] + [e for key in keys for e in pairs[key]]
                t = tuple(heights.count(v) for v in SQUARE)
                if max(t) <= 2 and all(sum(t[i] for i in line) <= 4 for line in lines):
                    out.add(t)
    return out


def check():
    rows = profiles()
    print('Square profiles',len(rows))
    for t in rows:
        # Opposite missing corners leave the six roots plus origin.
        if t[0] == t[8] == 0:
            assert t[4] >= 1
        x = sorted((t[1], t[7]))
        y = sorted((t[3], t[5]))
        roots = sorted((sum(x),sum(y)))
        corners = sorted((t[0]+t[8],t[2]+t[6]))
        if t[4] == 0:
            assert roots == [3,4]
        if t[4] == 1:
            assert roots in ([2,2],[2,3],[3,3])
            if roots == [2,2]:
                assert x == y == [1,1]
            if roots == [2,3]:
                assert [0,2] in (x,y) and corners == [0,3]
    for o in [0,1]:
        remain = Counter()
        for a,b,c,d in product(range(5-o), repeat=4):
            w = a+b+c+d
            good = {7} if o == 0 else {4,5,6}
            e = sum(x+y in good for x,y in product((a,b),(c,d)))
            z = 32-4*o-2*w+e
            if min(3*w,32)+z+o >= 43:
                remain[w,e] += 1
        print('Origin',o,'surviving profiles by (W, exceptions)',sorted(remain.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O for exact checks')
    check()
