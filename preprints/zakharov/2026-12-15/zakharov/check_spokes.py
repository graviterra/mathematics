"""Exact weighted-pair check for the rank-five tetrahedron.

Use --tables with a directory of fasttables{19,20}.txt, one ten-integer
tuple per line. Otherwise run with the study directory on PYTHONPATH
to derive the tables via lifts.main. The Lean companion replays the
two hard matrix instances. Its inputs can be compared byte for byte
with --compare. Python 3.10+.
"""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import permutations, product
from pathlib import Path

R = range(5)
SHA256 = {
    19: "b9198be404b8febcd63c2f4d3bde92dd0c74fe08475cfddea6d021754a379bfc",
    20: "d98352554b9e662b001d8c0cd6e7e561118b80231a20e6ba37ce94282c4666f5",
}
TRI = [(i, j, 3 - i - j) for i in range(4) for j in range(4 - i)]
# Orient the base cycle from its third corner to its second, to its first.
SIDES = ((0, 1, 2, 3), (3, 6, 8, 9), (9, 7, 4, 0))
LONG = {
    (1, 4, 4, 0), (2, 1, 4, 2), (3, 3, 3, 0), (2, 2, 2, 3), (1, 2, 2, 4),
    (0, 3, 3, 3), (3, 0, 3, 3), (4, 4, 1, 0), (3, 1, 4, 1), (2, 3, 3, 1),
    (0, 4, 4, 1), (2, 4, 1, 2), (3, 3, 0, 3), (0, 1, 4, 4), (4, 2, 2, 1),
    (3, 2, 2, 2), (1, 3, 3, 2), (1, 4, 1, 3),
}


def require(test, message):
    if not test:
        raise ValueError(message)


def load_tables(folder):
    tables = set()
    for m, expected in ((19, 2580), (20, 24)):
        if folder is None:
            import lifts
            require(tuple(lifts.TRI) == tuple(TRI), "facet order")
            require(lifts.q.nine_profiles(3) == LONG, "four-level profiles")
            data = set(lifts.main(m))
        else:
            lines = (folder / f"fasttables{m}.txt").read_text().splitlines()
            data = {tuple(map(int, s.split())) for s in lines}
        require(len(data) == expected and all(len(t) == 10 and sum(t) == m
                and all(i in R for i in t) for t in data), "table population")
        rows = "".join(" ".join(map(str, row)) + "\n" for row in sorted(data))
        require(sha256(rows.encode()).hexdigest() == SHA256[m], "table digest")
        tables.update(data)
    return tables


def long(line):
    return sum(line) <= 8 or line in LONG


def centered(x, y, c):
    return x + y + c <= 8 or (x, c, y) in ((1, 4, 4), (4, 4, 1))


def edges(f):
    return tuple(tuple(f[i] for i in side) for side in SIDES)


def anchor(f):
    return all(long(e) for e in edges(f)) and all(
        centered(f[i], f[j], f[5]) for i, j in ((1, 8), (2, 7), (4, 6))
    )


def orbit(f):
    return {tuple(f[TRI.index(tuple(t[i] for i in p))] for t in TRI)
            for p in permutations(range(3))}


def representatives(tables):
    remaining = {f for f in tables if anchor(f)}
    while remaining:
        f = min(remaining)
        block = orbit(f)
        require(block <= remaining, "orbit mismatch")
        yield f
        remaining -= block


@lru_cache(None)
def spokes(w, a):
    return [(x, y) for x, y in product(R, repeat=2) if long((w, x, y, a))]


def matrix(tables, m, a, edge):
    """The face over (w,u,p,v) has vertices w,v,a and unknown center c."""
    w, u, p, v = edge
    H = {}
    for x, y in spokes(w, a):
        for X, Y in spokes(v, a):
            for c in reversed(R):
                if not (centered(x, X, c) and centered(y, p, c) and centered(Y, u, c)):
                    continue
                face = (w, u, p, v, x, c, X, y, Y, a)
                if sum(face) > m or (sum(face) > 18 and face not in tables):
                    continue
                H[5 * x + y, 5 * X + Y] = 2 * c + x + y + X + Y
                break
    return H


def prepare(graph, cut):
    peaks = [max(t.values(), default=0) for t in graph]
    return [{p: s for p, s in t.items() if s + sum(peaks) - peaks[i] >= cut}
            for i, t in enumerate(graph)]


def bounds(t):
    left, right = [0] * 25, [0] * 25
    for (x, y), score in t.items():
        left[x] = max(left[x], score)
        right[y] = max(right[y], score)
    return left, right


def prune(graph, cut):
    budgets = list(map(bounds, graph))
    reduced = []
    for i, t in enumerate(graph):
        before = budgets[i - 1][1]
        after = budgets[(i + 1) % 3][0]
        reduced.append({(u, v): s for (u, v), s in t.items()
                        if s + before[u] + after[v] >= cut})
    return reduced, budgets


def pack(values):
    require(all(x < 32 for x in values), "overflow")
    return sum(x * 32**i for i, x in enumerate(values))


def lean_matrix(f, a, graph, passes):
    m = sum(f)
    cut = 2 * (43 - m - a)
    name = f"hard{m}"
    chunks = [f"/-- Maximal facet {f}, opposite weight {a}. -/",
              f"def {name} : Graph :="]
    lists = []
    for t in graph:
        entries = [f"⟨{u},{v},{s}⟩" for (u, v), s in sorted(t.items())]
        lists.append("[" + ",\n    ".join(", ".join(entries[i:i+6])
                     for i in range(0, len(entries), 6)) + "]")
    chunks.append("  ⟨" + ",\n   ".join(lists) + "⟩")
    chunks.append(f"\nprivate def {name}Bounds : List Pass :=")
    pp = []
    for budgets in passes:
        pp.append("⟨" + ",\n    ".join(f"⟨{pack(l)},{pack(r)}⟩" for l, r in budgets) + "⟩")
    chunks.append("  [" + ",\n   ".join(pp) + "]")
    chunks.append(f"""
set_option maxHeartbeats 3000000 in
theorem {name}_reject : ¬ {name}.Hit {cut} := by
  apply rejects_sound (ps := {name}Bounds)
  decide +kernel

assert_kernel_only Zakharov.Spokes.{name}_reject
""")
    return "\n".join(chunks)


def verify(tables):
    @lru_cache(None)
    def cached(m, a, e):
        return matrix(tables, m, a, e)

    reps = list(representatives(tables))
    count = Counter(map(sum, reps))
    require(count == {19: 370, 20: 5}, "orbit counts")
    print("Admissible oriented rows", sum(map(anchor, tables)), "orbits", dict(count))
    chunks = ["import TetraStereo.ZakharovSpokes\n",
              "/-! Generated by check_spokes.py. Inputs are prepared pair weights. -/\n",
              "namespace Zakharov.Spokes\n"]
    stats = Counter()
    for f, a in product(reps, R):
        m = sum(f)
        cut = 2 * (43 - m - a)
        graph = prepare([cached(m, a, e) for e in edges(f)], cut)
        current = graph
        passes = []
        for _ in range(2):
            current, budgets = prune(current, cut)
            passes.append(budgets)
            if not all(current):
                break
        require(not all(current), f"survivor {f} {a}")
        stats[len(passes)] += 1
        if len(passes) == 2:
            print("Second pass", f, "opposite", a, "matrix sizes", list(map(len, graph)))
            chunks.append(lean_matrix(f, a, graph, passes))
    require(stats == {1: 1873, 2: 2}, "number of rounds")
    print("Eliminated after one / two passes", stats[1], stats[2])
    chunks.append("end Zakharov.Spokes\n")
    return "\n".join(chunks)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tables", type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--compare", type=Path)
    group.add_argument("--write", type=Path)
    args = parser.parse_args()
    lean = verify(load_tables(args.tables))
    if args.compare:
        require(lean.encode() == args.compare.read_bytes(), "Lean data mismatch")
        print("Lean data match")
    if args.write:
        args.write.write_bytes(lean.encode())


if __name__ == "__main__":
    main()
