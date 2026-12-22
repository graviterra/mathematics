"""Exhaust the fixed-control star construction on two three-bit sectors.

Run with Python 3.10+ and no packages. Each point lists the controls first.
We test the binary subspaces before passage to exterior powers or limits.
"""

from collections import Counter
from functools import cache
from itertools import combinations, permutations, product


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


@cache
def cube(n):
    return tuple(product((0, 1), repeat=n))


def subsets(n):
    return [s for m in range(n + 1) for s in combinations(range(n), m)]


def project(x, indices):
    return tuple(x[i] for i in indices)


def xor(x, y):
    return tuple(a ^ b for a, b in zip(x, y, strict=True))


def affine_maps(d):
    # Enumerate candidate images of zero and each basis vector.
    for columns in product(cube(d), repeat=d + 1):
        table = {}
        for y in cube(d):
            image = columns[0]
            for i, bit in enumerate(y, start=1):
                if bit:
                    image = xor(image, columns[i])
            table[y] = image
        if len(set(table.values())) == 2**d:
            yield table


def charts(k, d):
    controls = cube(k)
    data_maps = tuple(affine_maps(d))
    for order in permutations(range(k)):
        for flips in controls:
            sigma = {b: xor(project(b, order), flips) for b in controls}
            for family in product(data_maps, repeat=len(controls)):
                yield {b + y: sigma[b] + table[y]
                       for b, table in zip(controls, family, strict=True)
                       for y in cube(d)}


def stars(k, d):
    # The first point has all-zero data and will fix the additive constant.
    for b in cube(k):
        main = tuple(b + y for y in cube(d))
        for satellites in product(cube(d), repeat=k):
            yield main + tuple(b[:i] + (1 - b[i],) + b[i + 1:] + y
                               for i, y in enumerate(satellites))


@cache
def functions(k, d):
    """V_t modulo constants, in the order used by stars(k,d)."""
    return frozenset(
        tuple(sum(a * b for a, b in zip(u, y, strict=True)) % 2 for y in cube(d))
        + free
        for u in cube(d) for free in cube(k)
    )


def normalize(values):
    return tuple(v ^ values[0] for v in values)


def partition(images, indices):
    # Canonical cell numbers make this independent of output names.
    cells = {}
    return tuple(cells.setdefault(p, len(cells))
                 for p in (project(y, indices) for y in images))


def intrinsic(space, cells):
    """Retain all functions constant on every restricted cell."""
    pairs = [(i, cells.index(c)) for i, c in enumerate(cells) if cells.index(c) != i]
    return frozenset(f for f in space if all(f[i] == f[j] for i, j in pairs))


def span(images, indices):
    """Independently enumerate the binary span of selected output bits."""
    basis = {(0,) * len(images)}
    for i in indices:
        column = normalize(tuple(y[i] for y in images))
        basis |= {xor(f, column) for f in basis}
    return basis


def check_charts(k, d):
    n = k + d
    samples = tuple(stars(k, d))
    sample_sets = {frozenset(t): t for t in samples}
    check(len(sample_sets) == len(samples) == 2 ** (k * (d + 1)), (k, d, "sample count"))
    space = functions(k, d)
    selections = subsets(n)
    distinct_charts, partitions = set(), set()
    gate = tuple((x, y, z ^ (x & y)) for x, y, z in cube(3))
    checks = 0
    for g in charts(k, d):
        full = tuple(g[x] for x in cube(n))
        check(len(set(full)) == 2**n and full not in distinct_charts, full)
        distinct_charts.add(full)
        partitions.update(partition(full, s) for s in selections)
        for t in samples:
            images = tuple(g[x] for x in t)
            target = sample_sets[frozenset(images)]
            pullback = tuple(target.index(y) for y in images)
            check({normalize(project(f, pullback)) for f in space} == space, t, full)
            for s in selections:
                actual = intrinsic(space, partition(images, s))
                check(actual == span(images, s) and len(actual) == 2**len(s), t, full, s)
                checks += 1
    check(gate in distinct_charts, "missing Toffoli")
    check(len(distinct_charts) == {1: 1152, 2: 128}[k], "wrong group order")
    counts = Counter(len(set(p)) for p in partitions)
    print(f"k={k}, d={d}  charts={len(distinct_charts)}  stars={len(samples)}"
          f"  transported spaces={len(samples)*len(distinct_charts)}  Toffoli=yes")
    print(f"  rank and intrinsic span checks={checks}  distinct partitions by cells={dict(sorted(counts.items()))}")


def check_padding(k, d):
    n = k + d
    space = functions(k, d)
    checks = 0
    for block in subsets(n)[1:-1]:
        other = tuple(i for i in range(n) if i not in block)
        c = sum(i < k for i in block)
        e = len(block) - c
        local_stars = {(t[0], frozenset(t)): t for t in stars(c, e)}
        multiplicities = Counter()
        local_charts = tuple(charts(c, e))
        for t in stars(k, d):
            projected = tuple(project(x, block) for x in t)
            local = local_stars[projected[0], frozenset(projected)]
            multiplicities[local] += 1
            lift = tuple(local.index(y) for y in projected)
            outside = partition(t, other)
            complement = intrinsic(space, outside)
            for g in local_charts:
                images = tuple(g[y] for y in local)
                for s in subsets(len(block)):
                    cells = partition(images, s)
                    active = intrinsic(functions(c, e), cells)
                    lifted = {project(f, lift) for f in active}
                    labels = project(cells, lift)
                    check(lifted == intrinsic(space, labels), block, t, g, s)
                    padded = intrinsic(space, tuple(zip(labels, outside, strict=True)))
                    sums = {xor(f, h) for f in lifted for h in complement}
                    check(padded == sums and len(sums) == len(active) * 2**len(other),
                          block, t, g, s)
                    checks += 1
        check(len(multiplicities) == len(local_stars)
              and len(set(multiplicities.values())) == 1, block, multiplicities)
    print(f"  uniform sample restriction on all 6 proper nonempty blocks"
          f"  direct-sum padding checks={checks}")


def check_control_shear():
    t = ((0, 0, 0), (0, 0, 1), (1, 0, 0), (0, 1, 1))
    images = tuple((x ^ y, y, z) for x, y, z in t)
    s = (0, 2)
    actual = intrinsic(functions(2, 1), partition(images, s))
    direct = span(images, s)
    check(len(actual) == 8 and len(direct) == 4 and direct < actual, "shear")
    print("Control shear (x XOR y, y, z), select first and last bits:"
          " intrinsic dimension=3, selected span dimension=2 (expected failure)")


if __name__ == "__main__":
    for controls, data in ((2, 1), (1, 2)):
        check_charts(controls, data)
        check_padding(controls, data)
    check_control_shear()
    print("PASS  Finite binary checks only.")
