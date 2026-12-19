"""Exact checks for eight views and the 392-partition construction. Python 3.10+."""
from collections import Counter
from itertools import combinations, permutations

# Bit masks encode blocks and functions. X is the unordered split 0123 | 4567.
ALL = 255
X = 15
POINTS = range(8)
SIDES = (X, X ^ ALL)
QUESTIONS = {X} | {
    h for h in range(128) if all((h & s).bit_count() == 2 for s in SIDES)
}
ZERO = frozenset({0})
SPACE = frozenset(u for u in range(16) if u.bit_count() % 2 == 0)


def blocks(*hs):
    return frozenset(hs)


def split(h):
    return blocks(h, h ^ ALL)


def atoms(h):
    return frozenset(1 << i for i in POINTS if h >> i & 1)


def meet(p, q):
    """Joint observation."""
    return frozenset(x & y for x in p for y in q if x & y)


def refines(q, p):
    return all(any(x & y == x for y in p) for x in q)


def matchings(h):
    if not h:
        yield frozenset()
        return
    a = h & -h
    for b in atoms(h ^ a):
        for tail in matchings(h ^ a ^ b):
            yield tail | {a | b}


def slot_side(b):
    return X if b >= 4 else X ^ ALL


def restrict(f, b):
    return f & 15 if b >= 4 else f >> 4


def line(f, b):
    return blocks(0, restrict(f, b) ^ (15 if f >> b & 1 else 0))


def plane(m, b):
    edge = next(e for e in m if e >> b & 1)
    j = restrict(edge, b)
    if j:
        return frozenset(u for u in SPACE if not u & j)
    internal = next(e for e in m if e & slot_side(b) == e)
    i = restrict(internal, b)
    return blocks(0, 15, i, i ^ 15)


def active(f, h, b):
    return h == slot_side(b) if f == X else bool(h >> b & 1)


def dim(s):
    assert len(s) in {1, 2, 4, 8}
    return len(s).bit_length() - 1


def rank(w):
    return sum(map(dim, w))


def make_spaces():
    spaces = {blocks(ALL): (ZERO,)*8, atoms(ALL): (SPACE,)*8}
    for m in matchings(ALL):
        spaces[m] = tuple(plane(m, b) for b in POINTS)
    for f in QUESTIONS:
        spaces[split(f)] = tuple(line(f, b) for b in POINTS)
        for h in split(f):
            c = h ^ ALL
            spaces[atoms(h) | {c}] = tuple(
                SPACE if active(f, h, b) else line(f, b) for b in POINTS)
            for p in matchings(h):
                g, j = [], []
                for b in POINTS:
                    if active(f, h, b):
                        values = {plane(p | q, b) for q in matchings(c)}
                        assert len(values) == 1
                        v = values.pop()
                        g.append(v)
                        j.append(v)
                    else:
                        g.append(line(f, b))
                        j.append(SPACE)
                spaces[p | {c}] = tuple(g)
                spaces[p | atoms(c)] = tuple(j)
    return spaces


def check_chains(w):
    assert len(w) == 392
    for p, v in w.items():
        assert sum(p) == ALL and set().union(*(atoms(e) for e in p)) == atoms(ALL)
        assert all(e.bit_count() in {1, 2, 4, 8} for e in p)
        assert rank(v) == sum(e.bit_count()*(4-e.bit_count().bit_length()) for e in p)
        for s in v:
            assert s <= SPACE and all(a ^ b in s for a in s for b in s)
    count = 0
    for p, q in permutations(w, 2):
        if len(p) < len(q) and refines(q, p):
            count += 1
            assert all(a <= b for a, b in zip(w[p], w[q]))
    assert count == 3774
    print(f"392 partitions, {count} strict comparable pairs. All inclusions verified.")


def check_frames(w):
    charts, frames, products = set(), 0, set()
    for f, g, r in combinations(QUESTIONS, 3):
        if len(meet(meet(split(f), split(g)), split(r))) != 8:
            continue
        frames += 1
        chart = frozenset((f, g, r, f ^ g, f ^ r, g ^ r, f ^ g ^ r))
        assert len(chart) == 7 and X in chart and chart <= QUESTIONS
        charts.add(chart)
        for b in POINTS:
            assert len({x ^ y ^ z for x in line(f, b) for y in line(g, b)
                        for z in line(r, b)}) == 8
        for h, k, t in permutations((f, g, r)):
            products.add((meet(split(h), split(k)), t))
    assert frames == 168 and len(charts) == 6
    tests = 0
    for m, r in products:
        allowed = {p for p in w if refines(m, p)}
        assert len(allowed) == 11
        for p in allowed:
            joined = meet(p, split(r))
            for b in POINTS:
                a, c = w[p][b], line(r, b)
                assert a & c == ZERO
                assert w[joined][b] == {x ^ y for x in a for y in c}
            tests += 1
    assert tests == 1848
    print(f"6 charts, 168 unordered frames. {tests} direct product identities.")


def check_independent_pairs(w):
    counts = Counter()
    for p, q in combinations((p for p in w if len(p) > 1), 2):
        if all(8*(a & b).bit_count() == a.bit_count()*b.bit_count()
               for a in p for b in q):
            counts[tuple(sorted((len(p), len(q))))] += 1
            joined = meet(p, q)
            assert joined in w
            for u, v, t in zip(w[p], w[q], w[joined]):
                assert u & v == ZERO
                assert {x ^ y for x in u for y in v} == t
    assert counts == {(2, 2): 99, (2, 3): 792, (2, 4): 456}
    print("All 1,347 nontrivial independent pairs give direct sums in all eight slots.")


def check_grid(w):
    def overlap(m, n):
        return sum(dim(u & v) for u, v in zip(w[m], w[n]))

    ms = list(matchings(ALL))
    assert len(ms) == 105
    hist = Counter()
    for m, n in combinations(ms, 2):
        common = m & n
        if len(common) == 2:
            h = sum(common)
            kept = min(h, h ^ ALL) in QUESTIONS
            hist[kept, overlap(m, n)] += 1
    assert hist == {(True, 12): 342, (False, 11): 288}
    for f in QUESTIONS:
        grid = [m for m in ms if refines(m, split(f))]
        assert len(grid) == 9
        for m, n in combinations(grid, 2):
            assert overlap(m, n) == (12 if m & n else 8)
    m = blocks(3, 20, 40, 192)  # 01 24 35 67
    n = blocks(3, 20, 72, 160)  # 01 24 36 57
    assert [b for b in POINTS if w[m][b] == w[n][b]] == [2, 4, 7]
    print("5,460 matching pairs screened. 342 retained neighbors at 12/8, 288 others at 11/8.")
    print("19 grids have all required diagonals and sides. Mixed example agrees at b=2,4,7.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run this replay.")
    data = make_spaces()
    check_chains(data)
    check_frames(data)
    check_independent_pairs(data)
    check_grid(data)
