"""Exhaustive integer check, using one representative per affine/color orbit.
Usage: python3 -B census.py 20. Uses only the Python standard library.
"""
import sys
from collections import defaultdict
from math import gcd


def alignments(x, n, steps):
    """All orientation-preserving-in-color alignments, including multiplicities."""
    for d in steps:
        y = sum(((x >> i) & 1) << ((d * i) % n) for i in range(n))
        for _ in range(n):
            yield y
            y = (y >> 1) | ((y & 1) << (n - 1))


def census(n):
    mask = (1 << n) - 1
    steps = [d for d in range(n) if gcd(n, d) == 1]
    seen = bytearray(1 << n)
    orbits = []
    for x in range(1 << n):
        if seen[x]:
            continue
        orbits.append(x)
        for y in alignments(x, n, steps):
            seen[y] = seen[mask ^ y] = 1
    assert all(seen)
    groups = [orbits] if len(orbits) > 1 else []
    k = 0
    witness = None
    ties = []
    while groups:
        k += 2
        assert k <= 2 * n
        witness = groups[0][:2]
        table = [d**k + (n - d)**k for d in range(n + 1)]
        next_groups = []
        for block in groups:
            by_self = defaultdict(list)
            for x in block:
                views = tuple(alignments(x, n, steps))
                diag = sum(table[(x ^ y).bit_count()] for y in views)
                # Equal records imply both diagonal and both cross moments agree.
                for group in by_self[diag]:
                    if diag == sum(table[(group[0] ^ y).bit_count()] for y in views):
                        group.append(x)
                        break
                else:
                    by_self[diag].append([x])
            for partition in by_self.values():
                next_groups.extend(group for group in partition if len(group) > 1)
        groups = next_groups
        ties.append(sum(len(g) * (len(g) - 1) // 2 for g in groups))
    pair = "-" if witness is None else "/".join(str(x) for x in witness)
    print(n, len(orbits), k, pair, ",".join(map(str, ties)) or "-", flush=True)


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) == 2 else 20
    if not 1 <= limit <= 24:
        raise SystemExit("Use a limit from 1 through 24 for this in-memory census.")
    print("n orbits order witness_decimal_masks unresolved_pairs_after_2_4_etc")
    for n in range(1, limit + 1):
        census(n)
