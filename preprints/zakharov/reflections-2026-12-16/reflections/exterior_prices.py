"""Integer checks for the outside-only pricing argument. No search heuristics."""

from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "investigation"))
import private4
import private5


def prices():
    for name, c, wv, hs in [
        ("one", 1, 2, [11]),
        ("line", 2, 2, [24, 20, 16]),
        ("triangle", 3, 0, [33, 26, 23, 17, 11]),
        ("line_plus_one", 3, 2, [35, 35, 35, 27, 26]),
    ]:
        for cap, h in enumerate(hs):
            yield name, c, cap, h, wv
    for d, e, flat, mask, cap, h, b, P, *_ in private4.bounds():
        v = 4 - e
        if e == 6 and not flat:
            v = 4 - (4 - d) * (3 - d) // 2
        assert P == 15 * (4 - e) + 9 * v
        yield "four", 4, cap, h, 4 - e + v
    for d, e, block, cap, h, b, P, *_ in private5.bounds():
        if (e == 10 and cap >= 7) or (e == 9 and cap >= 9):
            continue
        v = 5 - e
        if e >= 8:
            v = max(v, 5 - (5 - d) * (4 - d) // 2 - 2 * (e == 8))
        assert P == 15 * (5 - e) + 9 * v
        yield "five", 5, cap, h, 5 - e + v


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    counts = Counter()
    least = {}
    for name, c, cap, h, wv in prices():
        for t in range(cap + 1):
            b = max(0, t - c, 2 * t - 3 * c)
            price = 36 * c - 11 * t + 2 * b - 2 * h + 6 * wv
            counts[name] += 1
            least[name] = min(price, least.get(name, price))
            assert price >= 26, (name, c, t, h, wv)
    for key in sorted(counts):
        print(key, counts[key], "minimum", least[key])


if __name__ == "__main__":
    run()
