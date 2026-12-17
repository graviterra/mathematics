"""Lower bounds on residues outside A and one or two other carriers."""

import sys
from functools import cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "investigation"))
import private4
import private5

# Keys are lower bounds for the second palette. Values are doubled prices.
EXPECTED = {-5: 56, -4: 50, -3: 30, -2: 32, -1: 27, 0: 39, 1: 26}


def price_minima() -> dict[int, int]:
    """Retain second-palette credit up to one. A larger credit only helps."""
    result: dict[int, int] = {}

    def insert(c: int, cap: int, h: int, w: int, v: int) -> None:
        key = min(v, 1)
        for t in range(cap + 1):
            pairs = max(0, t - c, 2*t - 3*c)
            price = 36*c - 11*t + 2*pairs - 2*h + 6*(w + v)
            result[key] = min(result.get(key, price), price)

    for c, w, heights in (
        (1, 1, (11,)),
        (2, 1, (24, 20, 16)),
        (3, 0, (33, 26, 23, 17, 11)),
        (3, 1, (35, 35, 35, 27, 26)),
    ):
        for t, h in enumerate(heights):
            insert(c, t, h, w, w)
    for c, rows in ((4, private4.bounds()), (5, private5.bounds())):
        for row in rows:
            if c == 4:
                _, e, _, _, t, h, _, weighted, *_ = row
            else:
                _, e, _, t, h, _, weighted, *_ = row
                if (e == 10 and t >= 7) or (e == 9 and t >= 9):
                    continue
            w = c - e
            v, rem = divmod(weighted - 15*w, 9)
            assert rem == 0 and v >= w
            insert(c, t, h, w, v)
    assert result == EXPECTED
    return result


@cache
def outside(m: int, n: int, s: int) -> int:
    """Minimum credit on m-s retained carriers under the global price cap."""
    costs = {0: 0}
    for _ in range(m - s):
        updated: dict[int, int] = {}
        for credit, cost in costs.items():
            for v, p in EXPECTED.items():
                key = credit + v
                updated[key] = min(updated.get(key, cost+p), cost+p)
        costs = updated
    return 90 - 31*s + min(k for k, v in costs.items() if v + 26*s <= 12*n - 1098)


def main() -> None:
    if not __debug__:
        raise RuntimeError("Enable assertions")
    print("Doubled price minima", sorted(price_minima().items()))
    for m in range(5, 10):
        low = (1098 + 26*m + 11) // 12
        bounds = [[], []]
        for n in range(low, 113):
            first, second = (outside(m, n, s) for s in (1, 2))
            assert first >= 150 - n
            bounds[0].append(first)
            bounds[1].append(second)
        print("m", m, "starting N", low, "one", bounds[0], "two", bounds[1])


if __name__ == "__main__":
    main()
