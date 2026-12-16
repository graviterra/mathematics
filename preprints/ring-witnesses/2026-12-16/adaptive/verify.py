"""Verify adaptive 210-site trees directly from each block and each reachable reply."""

import json
from pathlib import Path

BASE = Path(__file__).resolve().parent
PERIODS = (2, 3, 5, 7)


def check(tree, queried, max_depth):
    if type(tree) is int:
        if tree not in (-1, -2, -3, -5, -7):
            raise ValueError("invalid leaf")
        return (1, len(queried))
    j, left, right = tree
    if (
        type(j) is not int
        or not 0 <= j < 210
        or j in queried
        or len(queried) >= max_depth
    ):
        raise ValueError("illegal site or depth")
    a, b = check(left, queried | {j}, max_depth)
    c, d = check(right, queried | {j}, max_depth)
    return (a + c, max(b, d))


def replay(tree, p, block, budget):
    if type(tree) is int:
        if -tree != p:
            raise ValueError("wrong period")
        return 1
    bit = (block >> (tree[0] % p)) & 1
    good = replay(tree[1 + bit], p, block, budget)
    if budget:
        return good + replay(tree[2 - bit], p, block, budget - 1)
    return good


for e, depth in enumerate((5, 10, 16, 21, 26, 32)):
    tree = json.loads((BASE / f"tree{e}.json").read_text())
    leaves, longest = check(tree, set(), depth)
    total = sum(
        replay(tree, p, block, e) for p in PERIODS for block in range(1, (1 << p) - 1)
    )
    print(
        f"Errors {e}, depth {longest}, leaves {leaves}, word-transcript pairs {total}"
    )
