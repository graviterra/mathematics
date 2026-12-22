"""Exact, self-contained checks for the finite examples in this research packet.

Run with ordinary Python 3.10+ and no third-party dependencies.
No Lean, project imports, network access, or input files are involved.
"""

from fractions import Fraction
from functools import reduce
from itertools import combinations, pairwise, permutations, product
from operator import and_, or_

Mask = int
Closure = tuple[Mask, ...]
FOUR = range(16)
BITS = (1, 2, 4, 8)


def contained(a: Mask, b: Mask) -> bool:
    return a & b == a


def closure(closed: list[Mask]) -> Closure:
    return tuple(reduce(and_, (f for f in closed if contained(x, f))) for x in FOUR)


def combine(c: Closure, d: Closure) -> Closure:
    """Product in PRODUCT.md. It suffices to partition the input."""
    return tuple(
        reduce(and_, (c[b] | d[a ^ b] for b in FOUR if contained(b, a))) for a in FOUR
    )


def anti_exchange(c: Closure) -> bool:
    for a in FOUR:
        outside = [i for i in BITS if not i & c[a]]
        for x, y in combinations(outside, 2):
            if c[a | x] & y and c[a | y] & x:
                return False
    return True


def least_generators(c: Closure) -> bool:
    return all(c[reduce(and_, (a for a in FOUR if c[a] == d))] == d for d in set(c))


def verify_four_labels() -> None:
    total = geometries = 0
    for mask in range(1 << 14):
        closed = [0, 15] + [i + 1 for i in range(14) if mask & (1 << i)]
        system = set(closed)
        if any(f & g not in system for f, g in combinations(closed, 2)):
            continue
        total += 1
        c = closure(closed)
        c2 = combine(c, c)
        c3 = combine(c, c2)
        c4 = combine(c2, c2)
        assert combine(c3, c) == c4
        assert c2 == closure(list({f | g for f in closed for g in closed}))
        assert c4 == tuple(reduce(or_, (c[i] for i in BITS if i & a), 0) for a in FOUR)
        assert anti_exchange(c) == least_generators(c)
        if anti_exchange(c):
            geometries += 1
            for stage in (c2, c3, c4):
                assert anti_exchange(stage) and least_generators(stage)
    assert (total, geometries) == (2271, 485)
    print(f"Products and generators: {total} closures, {geometries} convex geometries")


def verify_transposition() -> None:
    """All ternary 3x3 matrices. Every feasible face has counts in [0,4]^3.

    Scale strict inequalities to bounds one and take a nonnegative vertex.
    Its Cramer numerators are 3x3 determinants with entries of modulus
    at most one, hence at most four (maximize on the sign cube).
    """
    directions = tuple(product(range(5), repeat=3))[1:]
    rows = tuple(product((-1, 0, 1), repeat=3))
    successes = {
        row: sum(
            1 << j
            for j, w in enumerate(directions)
            if sum(x * y for x, y in zip(row, w)) < 0
        )
        for row in rows
    }

    def betti(matrix: tuple[tuple[int, ...], ...]) -> tuple[int, int]:
        a, b, c = (successes[row] for row in matrix)
        vertices = sum(bool(v) for v in (a, b, c))
        edges = sum(bool(e) for e in (a & b, a & c, b & c))
        loop = int(edges == 3 and not a & b & c)
        components = vertices - min(edges, 2)
        return components, loop

    total = 0
    for matrix in product(rows, repeat=3):
        assert betti(matrix) == betti(tuple(zip(*matrix)))
        total += 1
    assert total == 3**9
    print(f"Transpose, component counts and first Betti numbers: {total} matrices")


def verify_small_plateau() -> None:
    expected = [
        {"AC", "BD"},
        *[{"AB", "AC", "AD", "BC", "BD"}] * 3,
        *[{"ABD", "AC", "BC"}] * 3,
        {"ABC", "ABD"},
    ]
    beaten: set[frozenset[str]] = set()
    winners: set[str] = set()
    total = 0
    for n in range(1, 10):
        for x in range(n + 1):
            for y in range(n - x + 1):
                z = n - x - y
                a = 8 * (-5 * x + y + 4 * z)
                b = 8 * (-5 * x + 3 * y + 2 * z)
                scores = dict(zip("ABCDz", (a - n, -a - n, b + n, -b + n, 0)))
                best = max(scores.values())
                if list(scores.values()).count(best) == 1:
                    winners.add(max(scores, key=scores.__getitem__))
                beaten.add(frozenset(i for i, score in scores.items() if score < 0))
                total += 1
        if n >= 2:
            assert winners == set("ABCD")
            facets = {
                "".join(sorted(g)) for g in beaten if not any(g < h for h in beaten)
            }
            assert facets == expected[n - 2]
    assert total == 219
    print(f"Five labels: {total} count vectors through budget 9, all 8 stages agree")


def upper_intercepts(slopes: list[int], samples: list[Fraction]) -> list[Fraction]:
    """Intersections halfway between consecutive samples, ordered by slope."""
    order = sorted(range(len(slopes)), key=slopes.__getitem__)
    assert len(slopes) == len(set(slopes)) == len(samples) and samples == sorted(
        set(samples)
    )
    intercepts = [Fraction(0)] * len(order)
    for n, (i, j) in enumerate(pairwise(order)):
        midpoint = (samples[n] + samples[n + 1]) / 2
        intercepts[j] = intercepts[i] + midpoint * (slopes[i] - slopes[j])
    return intercepts


def verify_four_probes(k: int, m: int, base: int) -> None:
    """Check PLATEAU.md (3)-(5) by reducing the search to a lattice slice."""
    if k < 2 or m < 2:
        raise ValueError("The four-probe family requires k and m both at least two.")
    data: list[tuple[int, int]] = []
    u, v = 1, 0
    while len(data) < k:
        u, v = 3 * u + 4 * v, 2 * u + 3 * v
        if (u % m, v % m) == (1, 0):
            data.append((u, v))
    assert all(u * u - 2 * v * v == 1 for u, v in data)
    last, b = data[-1]
    a = last - b
    assert 0 < a < b and base > b + k + 2
    scale = b * base + b // m
    cutoff = m * (base + 1) + 1
    witnesses = [
        (v // m, base + (1 - u + v) // m, (b * u - last * v) // m, 1) for u, v in data
    ]

    def gains(x: int, y: int, t: int) -> list[int]:
        uu = (m * base + 1) * t + m * (x - y)
        vv = m * x
        return [3 * t - 2 * (u * uu - 2 * v * vv) for u, v in data]

    # For all |c| <= cutoff the absolute value of every gain is bounded
    # by cutoff times the largest absolute primitive coefficient.
    largest = max(abs(f) for p in ((1, 0, 0), (0, 1, 0), (0, 0, 1)) for f in gains(*p))
    left = upper_intercepts(
        [-2 * m * u for u, _ in data],
        [Fraction(j, b * j + 1) for j in range(k)],
    )
    right = upper_intercepts(
        [2 * (m * base + 1) * u - 3 for u, _ in data],
        [Fraction(1, scale - j) for j in range(k)],
    )
    offset = cutoff * largest + 1 - min(left + right)
    left = [offset + x for x in left]
    right = [offset + x for x in right]
    assert min(left + right) > cutoff * largest

    def scores(c: tuple[int, int, int, int]) -> list[Fraction]:
        x, y, s, t = c
        d = a * x + b * y + s - scale * t
        f = gains(x, y, t)
        return [l * d - g for l, g in zip(left, f)] + [
            -r * d - g for r, g in zip(right, f)
        ]

    seen = set()
    for j in range(k):
        for word in ((0, j, 1, 0), (0, 0, j, 1)):
            p = scores(word)
            assert max(p) > 0 and p.count(max(p)) == 1
            seen.add(p.index(max(p)))
    assert seen == set(range(2 * k))
    assert max(scores((0, 0, 0, 1))[:k]) < 0
    assert max(scores((0, 0, 1, 0))[k:]) < 0

    # On D=0 the first interesting word at t=m has exactly cutoff slots.
    # For t<m and fixed x, decreasing y by one reduces every F_i by 2m u_i.
    # Thus after checking the maximal feasible y and one predecessor, no
    # smaller y can give a new positive F_i at this x,t.
    tested = 0
    first = [cutoff] * k
    for t in range(1, m):
        for x in range(scale * t // a + 1):
            y, s = divmod(scale * t - a * x, b)
            f = gains(x, y, t)
            tested += 1
            assert max(f) <= t
            if max(f) <= 0:
                continue
            i = f.index(max(f))
            assert sum(g > 0 for g in f) == 1
            assert (x, y, s, t) == tuple(t * n for n in witnesses[i])
            assert max(gains(x, y - 1, t)) < 0
            first[i] = min(first[i], x + y + s + t)
    assert first == [sum(w) for w in witnesses]
    assert max(first) == base + 1 + (1 + 2 * b - last) // m
    for i, w in enumerate(witnesses):
        assert min(w) >= 0
        assert {j for j, score in enumerate(scores(w)) if score < 0} == {i, i + k}
    endpoint = (0, m * base + 1, 0, m)
    assert sum(endpoint) == cutoff and max(scores(endpoint)) == -3 * m
    print(
        f"Four probes, k={k}, m={m}: {tested} slice maxima, "
        f"temporary budgets {max(first)}..{cutoff - 1}, identity at {cutoff}"
    )


def verify_three_probes() -> None:
    """Evaluate the explicit winners and sharp lower-bound certificates."""
    targets = exposed = 0
    for k, r in product(range(2, 10), range(2, 9)):
        d = r * r - 1
        u, v = [1], [0]
        for _ in range(2 * k + 1):
            u.append(r * u[-1] + d * v[-1])
            v.append(u[-2] + r * v[-1])
        h = 4 * u[2 * k] ** 4
        for i in range(1, k + 1):
            a, b = u[2 * i], 2 * d * v[2 * i]
            assert a + b <= h and u[-1] * a < v[-1] * b
            scores = [
                Fraction(v[j], u[j] ** 2)
                * (u[j] * b - d * v[j] * a - Fraction(a + b, h))
                for j in range(2, 2 * k + 1, 2)
            ]
            assert scores[i - 1] == max(scores) > 0 and scores.count(max(scores)) == 1
            exposed += 1
        for mask in range(1, 1 << k):
            members = [i + 1 for i in range(k) if mask & (1 << i)]
            i, j = min(members), max(members)
            a, b = v[i + j], u[i + j]
            first = h * u[j - i] + 1
            assert a + b <= first and u[-1] * a < v[-1] * b
            values = [u[2 * t] * b - d * v[2 * t] * a for t in members]
            assert max(values) * h == first - 1
            assert u[2 * i] + u[2 * j] == 2 * u[j - i] * u[i + j]
            assert v[2 * i] + v[2 * j] == 2 * u[j - i] * v[i + j]
            targets += 1
    print(f"Three probes: {targets} root witnesses and {exposed} individual exposures")


def verify_directed_paths() -> None:
    orders = tuple(permutations(range(4)))
    words = [
        (a, b, c, n - a - b - c)
        for n in range(1, 16)
        for a in range(n + 1)
        for b in range(n - a + 1)
        for c in range(n - a - b + 1)
    ]
    results: dict[tuple[tuple[int, ...], ...], list[int]] = {}
    pairs = list(combinations(range(4), 2))
    tests = 0
    for graph in range(64):
        edges = {pair for i, pair in enumerate(pairs) if graph & (1 << i)}
        for order in orders:
            incoming = tuple(
                tuple(
                    i for i in range(j) if tuple(sorted((order[i], order[j]))) in edges
                )
                for j in range(4)
            )
            if incoming not in results:
                times = [0] * 16
                for word in words:
                    won = sum(
                        1 << j
                        for j, pred in enumerate(incoming)
                        if word[j] > sum(word[i] for i in pred)
                    )
                    sub = won
                    while sub:
                        if not times[sub]:
                            times[sub] = sum(word)
                        sub = (sub - 1) & won
                results[incoming] = times
            for mask in range(1, 16):
                chosen = {order[i] for i in range(4) if mask & (1 << i)}
                paths: dict[int, int] = {}
                for j in order:
                    if j in chosen:
                        paths[j] = 1 + sum(
                            count
                            for i, count in paths.items()
                            if tuple(sorted((i, j))) in edges
                        )
                assert results[incoming][mask] == sum(paths.values())
                tests += 1
    assert tests == 23040
    print(f"Oriented graphs on four vertices: {tests} labelled path-count checks")


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run without -O to keep exact checks enabled.")
    verify_four_labels()
    verify_transposition()
    verify_small_plateau()
    verify_four_probes(k=5, m=2, base=6000)
    verify_four_probes(k=3, m=4, base=16000)
    verify_three_probes()
    verify_directed_paths()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
