"""Independent exact finite checks for the simplex manuscript. Python 3.10+, standard library."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, isqrt, prod
from pathlib import Path
import json


def require(value, *details):
    if not value:
        raise ArithmeticError(details)


def primes(bound):
    return [p for p in range(2, bound + 1) if all(p % i for i in range(2, isqrt(p) + 1))]


def check_layers():
    # Direct search for the first violation on each side. Multiplicities on one
    # side, multisets of subsets on the other. Include composite order 4.
    examples = total = 0
    for modulus, n in [(2, 6), (3, 5), (4, 4), (5, 4), (6, 3)]:
        layers = [list(combinations(range(n), j)) for j in range(n // 2 + 1)]
        counts = [[] for _ in layers]
        for m in product(range(modulus), repeat=n):
            size, rem = divmod(sum(m), modulus)
            if not rem and 0 < size < len(layers):
                counts[size].append(m)
        for labels in combinations_with_replacement(range(modulus), n):
            total += 1
            for j in range(1, len(layers)):
                low = any(sum(a * b for a, b in zip(labels, m)) % modulus == 0
                          for m in counts[j])
                sums = [sum(labels[i] for i in subset) % modulus for subset in layers[j]]
                bad = any(choice[0] != choice[-1] and sum(sums[i] for i in choice) % modulus == 0
                          for choice in combinations_with_replacement(range(len(sums)), modulus))
                require(low == bad, labels, j)
                examples += 1
                if low:
                    break
    print("Scalar label multisets", total, "successive layer comparisons", examples)


def check_decomposition():
    tests = 0
    for p in range(2, 8):
        for m in product(range(p + 1), repeat=6):
            if sum(m) % p:
                continue
            tests += 1
            a = list(m)
            j = sum(m) // p
            for q in range(p, 0, -1):
                row = sorted(range(6), key=lambda i: -a[i])[:j]
                for i in row:
                    a[i] -= 1
                require(min(a) >= 0 and max(a) < q and sum(a) == j * (q - 1), m, row)
    print("Six-coordinate incidence decompositions", tests)


def two_rows(p, odd=False, exceptional=False):
    u, v = (1, 0), (0, 1)
    directions = [u, v] + [(1, t) for t in range(1, p)]
    if exceptional:
        require(p == 5 and odd)
        extra = [u, v] + [(t, (1-t) % p) for t in range(2, p)]
        directions = extra
    elif odd:
        extra = [u, v, (p-1, p-1)]
    else:
        extra = []
    return extra + directions + [((-x) % p, (-y) % p) for x, y in directions]


def heights(p, cols):
    out = Counter()
    for i, j in product(range(p), repeat=2):
        height, rem = divmod(sum((i * b + j * c) % p for b, c in cols), p)
        require(rem == 0 and bool(height) == bool(i or j), p, cols)
        out[height] += 1
    return dict(sorted(out.items()))


def check_pairs():
    total = 0
    for p in primes(97):
        for odd in (False, True):
            cols = two_rows(p, odd)
            h = heights(p, cols)
            expected = {0: 1, p: p*p - 1}
            if odd:
                b = (p-1)*(p-2)//2
                expected = {0: 1, p+1: p*p-1-b}
                if b:
                    expected[p+2] = b
            require(h == expected, h, expected)
            total += p*p
    print("Sharp rank-two codes through prime 97, words including zero", total)
    count = 0
    for p in primes(300):
        # Search all direction profiles that could violate the proposed bound.
        # The largest LHS minus RHS of (5) is immaterial. A violation needs
        # a non-positive difference. Increasing d3 only increases it.
        for d0 in range((p+1)//3 + 1):
            for d1 in range((p+1)//2 + 1):
                d3 = 5 + 2*d0 + d1
                if d0 + d1 + d3 > p + 1:
                    break
                d2 = p+1-d0-d1-d3
                require((d1+d3)*(p-2) > 3*(9*d0+4*d1+d2), p, d0, d1)
                count += 1
    print("Odd overlength profile boundary tests through prime 293", count)


def determinant(matrix):
    n = len(matrix)
    ans = 0
    for perm in permutations(range(n)):
        inv = sum(b < a for i, a in enumerate(perm) for b in perm[i+1:])
        ans += (-1)**inv * prod(matrix[i][j] for i, j in enumerate(perm))
    return ans


def check_small():
    for p, value in [(5, -10), (7, 196), (11, -234256)]:
        seq = range(1, (p+1)//2)
        M = [[2*(i*j % p)-p for i in seq] for j in seq]
        require(determinant(M) == value)
        for j in (2, 3):
            costs = set()
            for col in combinations_with_replacement(range(1, p), j):
                cost = 3*sum(sum(2*(x*c % p)-p for c in col)**2
                             for x in range(1, p))-p*(p-1)*(j % 2)*(p-2)
                paired = any(not (u+v) % p for u, v in combinations(col, 2))
                require(cost >= 0 and (cost == 0) == paired)
                if cost:
                    costs.add(cost)
            print("Prime", p, "class size", j, "min nonzero cost",
                  f"{min(costs)}/{p*(p-1)}", "det", value)


def vertices(cols, p):
    # The first two columns are the identity in the generator matrix. Use
    # the final vertex as affine origin. The first two basis vectors of the
    # lattice are the two generator rows divided by p, dropping the last entry.
    require(cols[:2] == [(1, 0), (0, 1)])
    d = len(cols) - 1
    rows = [[p, 0] + [-x for x, _ in cols[2:d]], [0, p] + [-y for _, y in cols[2:d]]]
    return rows + [[int(i == j) for i in range(d)] for j in range(2, d)] + [[0]*d]


def inspect_vertices(V):
    # Reconstruct the fundamental parallelepiped from coordinates alone.
    d = len(V)-1
    require(V[-1] == [0]*d and all(len(v) == d for v in V))
    require(V[2:-1] == [[int(i == j) for i in range(d)] for j in range(2, d)])
    p = V[0][0]
    require(V[0][:2] == [p, 0] and V[1][:2] == [0, p] and p > 1)
    # Unit rows eliminate the tails, giving Smith diagonal 1,...,1,p,p.
    coeff = Counter()
    for i, j in product(range(p), repeat=2):
        residues = [i, j] + [(-i*V[0][l]-j*V[1][l]) % p for l in range(2, d)]
        residues.append(-sum(residues) % p)
        require(all(sum(a*v[l] for a, v in zip(residues, V)) % p == 0 for l in range(d)))
        coeff[sum(residues)//p] += 1
    return dict(sorted(coeff.items()))


def coordinates():
    folder = Path(__file__).resolve().parent.parent / "data"
    records = json.loads((folder / "coordinates.json").read_text())
    for name, p, odd, exceptional, expected in [
        ("standard_15", 5, True, False, {0: 1, 6: 18, 7: 6}),
        ("exceptional_15", 5, True, True, {0: 1, 6: 21, 7: 1, 8: 1, 9: 1}),
        ("odd_31", 13, True, False, {0: 1, 14: 102, 15: 66}),
        ("even_30", 17, False, False, {0: 1, 14: 240, 15: 48})]:
        cols = two_rows(p, odd, exceptional)
        if name == "even_30":
            cols = cols[:15] + cols[18:33]
        V = records[name]
        require(V == vertices(cols, p))
        coeff = inspect_vertices(V)
        require(coeff == expected, name, coeff, expected)
        require(coeff == heights(p, cols))
        first = min(set(coeff) - {0})
        require(first == (6 if len(cols) == 15 else 14))
        points = coeff[first] + comb(len(V)-1+first, first)
        print(name, "h*", coeff, "first excess", first, "lattice points there", points)


def mixed():
    # Rank two in C_M x C_L, including prime powers and a prime only in M.
    # Section 6.2 uses b finite slopes, Lx minus the embedded second coordinate,
    # and, at odd length, a triple of total zero.
    cases = 0
    for M, L, a, odd in [(12, 3, 3, False), (25, 5, 6, True), (50, 25, 6, True),
                         (30, 15, 4, True), (63, 9, 3, False), (52, 13, 14, True),
                         (130, 65, 6, True), (289, 17, 14, False), (169, 169, 14, True)]:
        b = a - int(odd)
        chars = [(L, -1)] + [(1, j) for j in range(b)]
        cols = chars + [(-x, -y) for x, y in chars]
        if odd:
            cols += [(1, 0), (0, 1), (-1, -1)]
        require(len(cols) == 2*a + 2 + int(odd))
        for i, j in product(range(M), range(L)):
            numerator = sum((i*x + j*y*(M//L)) % M for x, y in cols)
            require(numerator % M == 0 and (not (i or j) or numerator >= a*M),
                    M, L, a, i, j)
            cases += 1
    print("Mixed and prime-power group elements checked", cases)



def higher_rank():
    # Enumerate every projective coefficient vector for binary quadratics,
    # including infinity in the evaluation directions. Opposite pairs give
    # height by support. The extra triple has height 1 or 2 when nonzero.
    p = 211
    nonsquare = next(t for t in range(1, p) if pow(t, (p-1)//2, p) == p-1)
    counts = Counter()
    for pos in range(3):
        for suffix in product(range(p), repeat=2-pos):
            a, b, c = (0,)*pos + (1,) + suffix
            zeros = int(c == 0) + sum((a + x*(b + c*x)) % p == 0 for x in range(p))
            u, v = (a + c*nonsquare) % p, b
            nonzero = int(bool(u or v))
            pairs = p + 1 - zeros
            tangent = int(bool(c or b))
            require(pairs >= 210 and pairs + nonzero >= 211 and pairs + tangent >= 211, a, b, c)
            counts[(zeros, nonzero)] += 1
    require(sum(counts.values()) == p*p + p + 1 and counts[(2, 1)] == comb(p+1, 2))
    print("Prime 211, ranks 3, 424 and 427 vertices, projective messages with both extensions",
          sum(counts.values()), "distribution", sorted(counts.items()))


def layers_with_distinct_points():
    # Planar labels provide examples reaching the second layer.
    count = Counter()
    for p, n in [(2, 4), (3, 5), (4, 4), (5, 4)]:
        grid = list(product(range(p), repeat=2))
        coeffs = [m for m in product(range(p), repeat=n) if sum(m) and sum(m) % p == 0]
        subsets = list(combinations(range(n), 2))
        choices = [a for a in combinations_with_replacement(range(len(subsets)), p)
                   if a[0] != a[-1]]
        for sites in combinations(grid[1:], n-1):
            points = [(0, 0)] + list(sites)
            if any(sum(m) == p and
                   all(sum(x*v[j] for x, v in zip(m, points)) % p == 0 for j in (0, 1))
                   for m in coeffs):
                count[p, 1] += 1
                continue
            low = any(sum(m) == 2*p and
                      all(sum(x*v[j] for x, v in zip(m, points)) % p == 0 for j in (0, 1))
                      for m in coeffs)
            sums = [tuple((points[x][j]+points[y][j]) % p for j in (0, 1))
                    for x, y in subsets]
            bad = any(all(sum(sums[i][j] for i in choice) % p == 0 for j in (0, 1))
                      for choice in choices)
            require(low == bad, points)
            count[p, 2 if low else 3] += 1
    # A non-failing third layer occurs for a six-point affine binary basis.
    # A failing third layer occurs for the six even-circuit positions below.
    for labels, fail in [([0, 1, 2, 4, 8, 15], 3), ([0, 1, 2, 4, 8, 16], 4)]:
        for size in (1, 2, 3):
            images = []
            for subset in combinations(labels, size):
                x = 0
                for value in subset:
                    x ^= value
                images.append(x)
            require((len(images) != len(set(images))) == (size == fail))
    print("Planar labels through layer two, (modulus, first failure or 3)",
          sorted(count.items()), "and two binary third-layer controls")

if __name__ == "__main__":
    layers_with_distinct_points()
    higher_rank()
    check_layers()
    check_decomposition()
    check_pairs()
    check_small()
    coordinates()
    mixed()
