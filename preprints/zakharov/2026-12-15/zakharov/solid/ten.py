"""Construct explicit local obstructions in twelve finite point lists."""

import json
from itertools import combinations

import charts


def rows(points):
    for i, j, k in combinations(range(len(points)), 3):
        a, b, c = points[i], points[j], points[k]
        normal = charts.cross(charts.diff(b, a), charts.diff(c, a))
        if not any(normal):
            yield [i, j, k]
            continue
        for ell in range(k + 1, len(points)):
            d = points[ell]
            if charts.dot(normal, charts.diff(d, a)) != 0:
                continue
            pairs = [(a, b, c, d), (a, c, b, d), (a, d, b, c)]
            if all(
                any(charts.cross(charts.diff(y, x), charts.diff(w, z)))
                for x, y, z, w in pairs
            ):
                yield [i, j, k, ell]


if __name__ == "__main__":
    data = []
    for vertices in charts.MODELS:
        pts = charts.sites(vertices)
        data.append({"points": pts, "blocks": sorted(rows(pts))})
    print(json.dumps(data, separators=(",", ":")))
