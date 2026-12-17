"""Exact checks of the three lifts and the dimensions of their height spaces."""

import json
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path

from check_doubles import LINKS, SITES
from check_heights import check, eliminate
from cycle_bounds import CYCLES
from extremal import SURVIVORS

HERE = Path(__file__).resolve().parent


def rank(rows):
    """Integer elimination. Rows may have more columns than pivots."""
    pivots = {}
    for row in rows:
        r = {i: x for i, x in enumerate(row) if x}
        while r:
            i = min(r)
            if i not in pivots:
                pivots[i] = r
                break
            r = eliminate(r, pivots[i], i)
    return len(pivots)


def cyclic(heights):
    """List cycles with label choices, including the loops, in each link."""
    for link in LINKS:
        cycles = []
        for mask in (*CYCLES, 1 << 12):
            sites = [v for j, v in enumerate(link) if mask >> j & 1]
            cycles.extend(
                product(*[[(v, t) for t in range(len(heights[v]))] for v in sites])
            )
        if gcd(*map(len, cycles)) == 1:
            yield cycles
        else:
            yield []


def verify(heights, charts, cycles):
    """Check both endpoints and retain the normalized integer cycle sums."""
    system = []
    for (a, g), link in zip(charts, cycles, strict=True):
        assert g > 0
        ends = ([], [])
        sums = []
        for cycle in link:
            k = len(cycle)
            m = (sum(heights[v][t] for v, t in cycle) - k * a) / g
            assert m.denominator == 1 and 0 <= m <= k
            sums.append(int(m))
            if m == 0 or m == k:
                ends[int(m == k)].append(k)
        for lengths in ends:
            assert not lengths or lengths == [1] or gcd(*lengths) > 1
        system.append(tuple(sums))
    return tuple(system)


def normalized(heights, cycles, option):
    """Read cycle sums from one choice of gauged link rows.

    A single loop fixes the origin. If all other cycles lie above it, it is
    at zero. If they lie below it, shift the interval [-1,0] up to [0,1].
    """
    systems = []
    for i, link in enumerate(cycles):
        p = option[i]
        sums = []
        for cycle in link:
            if len(cycle) == 1:
                sums.append(cycle[0][1])
            else:
                sums.append(sum(p[v] + t * p.get(v + 32, 0) for v, t in cycle))
        if any(m < 0 for m in sums):
            assert len(heights[32 + i]) == 1
            sums = [m + len(c) for m, c in zip(sums, link, strict=True)]
        systems.append(tuple(sums))
    return tuple(systems)


def dimension(heights, cycles, system):
    """Dimension of projected solution space on the 42 individual heights."""
    labels = [(v, t) for v, hs in enumerate(heights) for t in range(len(hs))]
    assert len(labels) == 42
    rows = []
    for i, link in enumerate(cycles):
        for cycle, m in zip(link, system[i], strict=True):
            row = [int(v in cycle) for v in labels] + [0] * 16
            row[42 + 2 * i] = -len(cycle)
            row[43 + 2 * i] = -m
            rows.append(row)
    r, b = rank(rows), rank([r[42:] for r in rows])
    return r, b, 42 - r + b


def picture(heights):
    """Generate the seven independent horizontal-block deformations."""
    directions = []
    for a in range(7):
        column = []
        for i, hs in enumerate(heights):
            if len(hs) == 2:
                x, y, z, _ = SITES[i]
                idx = (
                    int(x > 0)
                    if x
                    else 2 + int(y > 0)
                    if y
                    else 4 + int(z > 0)
                    if z
                    else 6
                )
                assert hs == [-1, 1]
                column.extend([-int(idx == a), int(idx == a)])
            elif hs:
                assert hs == [0]
                column.append(0)
        directions.append(column)
    return directions


def witness(index, datum):
    heights = [[Fraction(v) for v in values] for values in datum["values"]]
    charts = [tuple(map(Fraction, pair)) for pair in datum["charts"]]
    assert len(heights) == 40 and len(charts) == 8
    assert all(len(hs) <= 2 and hs == sorted(set(hs)) for hs in heights)
    d, s = (int(datum[k], 16) for k in ("d", "s"))
    assert all(
        len(hs) == 2 * (d >> i & 1) + (s >> i & 1) for i, hs in enumerate(heights)
    )
    cycles = list(cyclic(heights))
    system = verify(heights, charts, cycles)
    reverse = [[-x for x in reversed(hs)] for hs in heights]
    reflected = verify(reverse, [(-a - g, g) for a, g in charts], cycles)
    found = []
    check(d, s, collect=found)
    signatures = {normalized(heights, cycles, p) for p in found}
    assert signatures == {system, reflected}
    assert len(found) == (1, 2, 2)[index]
    signature_rank = dimension(heights, cycles, system)
    assert signature_rank == ((44, 14, 12), (52, 16, 6), (51, 16, 7))[index]
    assert dimension(heights, cycles, reflected) == signature_rank
    points = [(1, *SITES[v], int(x)) for v, hs in enumerate(heights) for x in hs]
    assert all(x.denominator == 1 for hs in heights for x in hs)
    # The five trivial directions come from adding an affine function of the base.
    columns = list(zip(*(p[:5] for p in points), strict=True))
    assert rank(columns) == 5
    if index == 0:
        for i, vec in enumerate(picture(heights)):
            columns.append(vec)
            values = iter(vec)
            h1 = [[x + next(values) for x in hs] for hs in heights]
            c1 = charts.copy()
            c1[i] = (Fraction(-2), Fraction(4))
            assert verify(h1, c1, cycles) == system
    else:
        columns.append([p[-1] for p in points])
        if index == 2:
            # Change the gap at the positive first axis, preserving its center.
            h1, c1 = heights.copy(), charts.copy()
            h1[33] = [heights[33][0] - 1, heights[33][1] + 1]
            a, g = charts[1]
            c1[1] = (a - 1, g + 2)
            assert verify(h1, c1, cycles) == system
            columns.append(
                [
                    int(y - x)
                    for a, b in zip(heights, h1, strict=True)
                    for x, y in zip(a, b, strict=True)
                ]
            )
    assert rank(columns) == signature_rank[-1]
    print(
        f"Mask {index + 1}, {len(found)} compatible choices, "
        f"ranks {signature_rank}, {len(columns) - 6} free ratios"
    )
    return points


def main():
    data = json.loads((HERE / "witnesses.json").read_text())
    assert len(data) == 3
    assert {(int(w["d"], 16), int(w["s"], 16)) for w in data} == SURVIVORS
    for index, datum in enumerate(data):
        witness(index, datum)


if __name__ == "__main__":
    main()
