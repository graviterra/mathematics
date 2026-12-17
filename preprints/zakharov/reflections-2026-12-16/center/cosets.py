"""Small residue checks for centered ternary configurations."""

from itertools import combinations, combinations_with_replacement, product

GRID = list(product((-1, 0, 1), repeat=5))


def sites(weights, modulus, residue):
    return [x for x in GRID if sum(a*b for a, b in zip(x, weights)) % modulus == residue]


def rank(rows):
    a = list(rows)
    r = 0
    for j in range(5):
        k = next((k for k in range(r, len(a)) if a[k][j]), None)
        if k is None:
            continue
        a[k], a[r] = a[r], a[k]
        for k in range(r + 1, len(a)):
            x, y = a[r][j], a[k][j]
            if y:
                a[k] = tuple(x*t - y*u for t, u in zip(a[k], a[r]))
        r += 1
    return r


def disjoint_triples(rows):
    used = set()
    for x, y in combinations(rows, 2):
        if x in used or y in used:
            continue
        total = [a+b for a, b in zip(x, y)]
        if any(t % 2 for t in total):
            continue
        z = tuple(t // 2 for t in total)
        if z in rows and z not in used:
            assert len({x, y, z}) == 3
            used.update([x, y, z])
    return len(used) // 3


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    for modulus, rhs in ((4, 2), (5, 1), (8, 4), (8, 0)):
        total = large = 0
        for w in combinations_with_replacement(range(modulus // 2 + 1), 5):
            if modulus == 5 and 0 in w:
                continue
            if modulus != 5 and sum(x % 2 for x in w) < 4:
                continue
            total += 1
            rows = sites(w, modulus, rhs)
            if len(rows) <= 42:
                continue
            large += 1
            if modulus == 8:
                assert rank(rows) < 5
                reason = "linear rank < 5"
            elif modulus == 4 and w == (1, 1, 1, 1, 2):
                sizes = [sum(x[-1] == k for x in rows) for k in (-1, 0, 1)]
                assert sizes == [21, 20, 21]
                assert all(abs(sum(x[:4])) in (0, 4) for x in rows if x[-1])
                reason = "two outside slices, each capped at 11"
            else:
                loss = disjoint_triples(rows)
                assert len(rows) - loss <= 42
                reason = f"{loss} disjoint midpoint triples"
            print(modulus, rhs, w, len(rows), reason)
        print("Modulus", modulus, "target", rhs, "profiles", total, "over 42", large)


if __name__ == "__main__":
    main()
