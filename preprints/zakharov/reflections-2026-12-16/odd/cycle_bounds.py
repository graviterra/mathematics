"""Necessary link constraints, with edges numbered as in the accompanying note."""

from functools import lru_cache
from itertools import permutations

EDGES = tuple(permutations(range(4), 2))
CYCLES = tuple(
    sum(1 << EDGES.index(e) for e in zip(t, t[1:] + t[:1]))
    for length in (2, 3, 4)
    for t in permutations(range(4), length)
    if t[0] == min(t)
)
assert len(CYCLES) == len(set(CYCLES)) == 20
FULL = (1 << 12) - 1


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask -= bit


def compatible(lengths):
    return 3 not in lengths or len(lengths) == 1


def lengths_in(mask):
    return {c.bit_count() for c in CYCLES if c & mask == c}


@lru_cache(None)
def caps(q):
    """Maximal sets of edges allowed to have upper height one."""
    eligible = set()
    for mask in range(FULL + 1):
        lengths = lengths_in(mask)
        if compatible(lengths) and (q < 2 or not lengths):
            eligible.add(mask)
    return [
        m
        for m in sorted(eligible)
        if all((m | b) not in eligible for b in bits(FULL ^ m))
    ]


@lru_cache(None)
def permits(active, doubled, q):
    """Try all maximal upper masks against the lower endpoint requirements."""
    cycles = [(c, (c & doubled).bit_count()) for c in CYCLES if c & active == c]
    for upper in caps(q):
        tight = set()
        for c, d in cycles:
            slack = (c & upper).bit_count() - d
            if slack < 0 or (q and not slack):
                break
            if not slack:
                tight.add(c.bit_count())
                if not compatible(tight):
                    break
        else:
            return True
    return False
