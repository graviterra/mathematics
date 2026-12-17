"""Two checks for the projected diagonal halfspace at 21 labels."""

from collections import Counter
from itertools import combinations, permutations, product

from check_even import SQUARE, profiles

SITES = [p for p in product((-1, 0, 1), repeat=3) if sum(p) >= 0]


def weights():
    load = Counter()
    total = 0

    def row(sites, weight, cap):
        nonlocal total
        total += weight * cap
        for v in sites:
            load[v] += weight

    for s, w in ((0, 3), (1, 4)):
        row([v for v in SITES if sum(v) == s], w, 9)
    for i in range(3):
        row([v for v in SITES if v[i] == 1], 4, 9)
    for i, j in combinations(range(3), 2):
        row([v for v in SITES if v[i] + v[j] == 0 and v[3 - i - j] == 0], 3, 4)
    for i, j in permutations(range(3), 2):
        row([v for v in SITES if v[i] == 1 and v[3 - i - j] == 0], 2, 4)
    assert total == 255 and all(load[v] == 12 for v in SITES)
    print("Sites", len(load), "weight", 12, "capacity", total)


def alternative():
    # Enforce two full positive planes, a weaker consequence of the 255 bound.
    tables = [dict(zip(SQUARE, t, strict=True)) for t in profiles() if t[0] == 0]
    assert len(tables) == 12
    other = [v for v in SITES if v[0] != 1 and v[1] != 1]
    assert len(other) == 4
    blocked = Counter()
    for a, b in product(tables, repeat=2):
        if any(a[1, z] != b[1, z] for z in (-1, 0, 1)):
            continue
        union = {(1, y, z): n for (y, z), n in a.items() if y + z >= -1}
        union.update({(x, 1, z): n for (x, z), n in b.items() if x + z >= -1})
        left = 21 - sum(union.values())
        need = {}
        for plane in (
            lambda v: v[0] == 0,
            lambda v: v[1] == 0,
            lambda v: v[2] == 1,
            lambda v: sum(v) == 0,
        ):
            (omit,) = [v for v in other if not plane(v)]
            used = sum(n for v, n in union.items() if plane(v))
            need[omit] = max(0, left + used - 9)
        assert set(need) == set(other)
        if max(need.values()) > 2:
            blocked["site"] += 1
        else:
            assert sum(need.values()) > left
            blocked["total"] += 1
    assert blocked == {"site": 13, "total": 3}
    print(
        "Compatible plane pairs",
        sum(blocked.values()),
        "excluded",
        sorted(blocked.items()),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    weights()
    alternative()
