"""Exhaustive 13-or-more double-site screen. Python 3.10+, standard library."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import gcd

from cycle_bounds import CYCLES, EDGES, FULL, bits, compatible, lengths_in, permits

MINIMUM = 13

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

TRIPLES = tuple(v for v in product((-1, 0, 1), repeat=4) if v.count(0) == 1)
AXES = tuple(product(range(4), (-1, 1)))
SITES = TRIPLES + tuple(
    tuple(sign if i == axis else 0 for i in range(4)) for axis, sign in AXES
)
B = [(x, y, x * y) for x, y in product((-1, 1), repeat=2)]
ALL_TRIPLES = (1 << 32) - 1
ALL_SITES = (1 << 40) - 1


def rows():
    """Local obstruction with a single extra slot and all other slots doubled."""
    lengths = [lengths_in(mask) for mask in range(FULL + 1)]
    result = []
    for loop in (0, 1):
        valid = [compatible(t) and (not loop or not t) for t in lengths]
        table = [None] * len(valid)
        for mask, ok in enumerate(valid):
            if not ok:
                continue
            old = lengths[mask] | ({1} if loop else set())
            singles = (1 << 12) if old else 0
            for c in CYCLES:
                missing = c & ~mask
                if missing.bit_count() == 1 and any(
                    gcd(c.bit_count(), j) == 1 for j in old
                ):
                    singles |= missing
            doubles = sum(b for b in bits(FULL ^ mask) if not valid[mask | b])
            table[mask] = (singles, doubles)
        result.append(table)
    return result


def link(i):
    axis, sign = AXES[i]
    cells = []
    for j, k in EDGES:
        v = tuple((x - y) // 2 for x, y in zip(B[j], B[k]))
        cells.append(TRIPLES.index(v[:axis] + (sign,) + v[axis:]))
    cells.append(32 + i)
    assert len(set(cells)) == 13
    for c in CYCLES:
        for k in range(4):
            total = sum(SITES[cells[b.bit_length() - 1]][k] for b in bits(c))
            assert total == c.bit_count() * SITES[32 + i][k]
    return tuple(cells)


def tables(local):
    """Represent the local lookup keys and the results as global bit masks."""
    result = {}
    for i in range(8):
        cells = LINKS[i]
        place = [
            sum(1 << cells[b.bit_length() - 1] for b in bits(m)) for m in range(8192)
        ]
        for loop in (0, 1):
            table = {
                place[m]: (place[pair[0]], place[pair[1]])
                for m, pair in enumerate(local[loop])
                if pair is not None
            }
            result[i, loop] = (place[FULL], table)
    return result


def passes_links(doubles, singles):
    for row in LINKS:
        q = 2 if doubles >> row[12] & 1 else (singles >> row[12] & 1)
        d = sum(1 << k for k, v in enumerate(row[:12]) if doubles >> v & 1)
        a = d | sum(1 << k for k, v in enumerate(row[:12]) if singles >> v & 1)
        if not permits(a, d, q):
            return False
    return True


def search(axis_mask, lookup, counts, examples, pending):
    incident = {
        1 << v: tuple(
            lookup[i, (axis_mask >> (32 + i)) & 1] for i in range(8) if v in LINKS[i]
        )
        for v in range(32)
    }
    assert all(len(t) == 3 for t in incident.values())

    def walk(mask, candidates, allowed, n):
        if n >= MINIMUM:
            score = allowed.bit_count()
            counts[n, score] += 1
            if score + 2 * n >= 43:
                pending.append((n, mask, allowed))
            if n not in examples or score > examples[n][0]:
                examples[n] = (score, mask, allowed)
        while candidates and n + candidates.bit_count() >= MINIMUM:
            bit = candidates & -candidates
            candidates -= bit
            new = mask | bit
            (a, ta), (b, tb), (c, tc) = incident[bit]
            sa, da = ta[new & a]
            sb, db = tb[new & b]
            sc, dc = tc[new & c]
            walk(
                new,
                candidates & ~(da | db | dc),
                allowed & ~(bit | sa | sb | sc),
                n + 1,
            )

    walk(axis_mask, ALL_TRIPLES, ALL_SITES ^ axis_mask, axis_mask.bit_count())


LINKS = tuple(link(i) for i in range(8))


def boundary_example(local):
    doubles, singles = 0xF5900F0000, 0x026FF009F6
    assert not doubles & singles
    assert (doubles.bit_count(), singles.bit_count()) == (12, 19)
    for row in LINKS:
        mask = sum(1 << k for k, v in enumerate(row[:12]) if doubles >> v & 1)
        extra = sum(1 << k for k, v in enumerate(row) if singles >> v & 1)
        blocked = local[(doubles >> row[12]) & 1][mask]
        assert blocked is not None and not blocked[0] & extra
    assert passes_links(doubles, singles)
    print("12-double boundary example passes both necessary tests")


def main():
    local = rows()
    for flag, table in enumerate(local):
        for m, pair in enumerate(table):
            if pair is not None:
                assert pair[1] == sum(
                    b for b in bits(FULL & ~m) if table[m | b] is None
                )
        cap = max(m.bit_count() for m, pair in enumerate(table) if pair is not None)
        print("axis doubled", flag, "maximum doubled edges", cap, flush=True)
    boundary_example(local)
    lookup = tables(local)
    counts, examples, pending = Counter(), {}, []
    for pattern in combinations_with_replacement(range(3), 4):
        mask = sum(1 << (32 + i) for i in range(8) if i % 2 < pattern[i // 2])
        search(mask, lookup, counts, examples, pending)
        print(
            "axis profile",
            "".join(map(str, pattern)),
            "cumulative",
            counts.total(),
            flush=True,
        )
    for n in sorted(examples, reverse=True):
        d, mask, allowed = examples[n]
        print("doubles", n, "survivors", d, "first ceiling", 2 * n + d)
        print("  histogram", [counts[n, i] for i in range(d + 1)])
        print(f"  witness doubles {mask:010x} survivors {allowed:010x}")
    assert sorted(examples) == list(range(MINIMUM, 21))
    assert [examples[n][0] for n in range(15, 21)] == [12, 10, 6, 4, 2, 0]
    tests = Counter()
    for n, mask, allowed in pending:
        for choice in combinations(bits(allowed), 43 - 2 * n):
            singles = sum(choice)
            tests[n] += 1
            assert not passes_links(mask, singles), (n, mask, singles)
    for n in sorted(tests, reverse=True):
        print("doubles", n, "link tests", tests[n], "survivors 0")
    print("No 43-label lift with at least", MINIMUM, "doubled sites")


if __name__ == "__main__":
    main()
