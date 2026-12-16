"""Cross-check the small census by direct all-step parity reads, without moments.
Run beside census.txt using Python 3.10 or later.
"""
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path


def representatives(n):
    # Work on strings. The census instead permutes bit masks.
    remaining = {format(i, f"0{n}b") for i in range(1 << n)}
    reps = []
    while remaining:
        x = min(remaining)
        reps.append(x)
        for step in range(n):
            if gcd(n, step) != 1:
                continue
            for start in range(n):
                word = "".join(x[(start + j * step) % n] for j in range(n))
                remaining.discard(word)
                remaining.discard(word.translate(str.maketrans("01", "10")))
    return reps


def read(x, offsets):
    n = len(x)
    return sum(
        sum(int(x[(a + i * d) % n]) for i in offsets) % 2
        for d in range(n) for a in range(n)
    )


def check(row):
    sn, count, order, _, profile = row.split()
    n = int(sn)
    reps = representatives(n)
    assert len(reps) == int(count)
    pairs = [(x, y) for i, x in enumerate(reps) for y in reps[:i]]
    k = 0
    out = []
    while pairs:
        k += 2
        assert k <= 2 * n
        for tail in combinations_with_replacement(range(n), k - 1):
            offsets = (0,) + tail
            values = {x: read(x, offsets) for x in {z for p in pairs for z in p}}
            pairs = [(x, y) for x, y in pairs if values[x] == values[y]]
            if not pairs:
                break
        out.append(len(pairs))
    assert (",".join(map(str, out)) or "-") == profile
    assert k == int(order)
    print(f"n={n:2} orbits={count:>2} order={k} unresolved={profile} PASS", flush=True)


if __name__ == "__main__":
    data = Path(__file__).with_name("census.txt").read_text().splitlines()
    for line in data[1:14]:
        check(line)
