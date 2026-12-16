"""Emit decision trees for the tetrahedral elimination with no outer line tests."""

import sys
from collections import defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path

import check_spokes as s
from generate_face import code, emit


def main(tables, target):
    t = s.load_tables(tables)
    extra = defaultdict(int)
    for f in t:
        if not s.anchor(f):
            if sum(f) != 19:
                raise ValueError("unexpected mass")
            extra[code(f[:4] + (f[9],))] |= 1 << (
                625 * f[5] + 25 * (5 * f[4] + f[7]) + 5 * f[6] + f[8]
            )
    with (target / "GeoActualData.lean").open("w") as out:
        print(
            """import TetraStereo.Combinatorics.GeoFaceRows
import TetraStereo.Combinatorics.GeoActualFast
import TetraStereo.Combinatorics.GeoActualBits

namespace Zakharov.Actual
open Face
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def extra (k : ℕ) : ℕ :=
  """
            + emit(sorted(extra.items()), "k")
            + """

def high19 (k : ℕ) := word19 k ||| extra k

def possible (m a : ℕ) (e : Side) :=
  let k := e.key a
  low e a ||| ((high19 k <<< (625*(19-e.mass a))) |||
    (if m == 20 then word20 k <<< (625*(20-e.mass a)) else 0))

def test (k a : ℕ) (t : Tree) :=
  let m := (Facet.read k).mass
  let E := possible m a
  t.check (2*(43-m-a)) (E (sideAB k)) (E (sideBC k)) (E (sideCA k))

structure Entry where
  key : ℕ
  cert : List Tree

def valid (r : Entry) :=
  (List.range 5).all fun a => test r.key a (r.cert[a]?.getD .stop)

end Zakharov.Actual""",
            file=out,
        )

    @lru_cache(None)
    def graph(m, a, e):
        # A state records the near- and far-end populations along a spoke.
        # Only retain the highest feasible center weight at each pair.
        w, u, p, v = e
        rows = []
        for x, y, X, Y in product(range(5), repeat=4):
            for c in reversed(range(5)):
                if max(x + X, y + p, Y + u) + c > 9:
                    continue
                face = (w, u, p, v, x, c, X, y, Y, a)
                if sum(face) > m or (sum(face) > 18 and face not in t):
                    continue
                rows.append((x + y + X + Y + 2 * c, 5 * x + y, 5 * X + Y))
                break
        return sorted(rows, reverse=True)

    def branch(G, cut):
        """Split a spoke to separate incompatible maxima, or stop at a safe bound."""
        if not all(G):
            return ".stop"
        peaks = [z[0][0] for z in G]
        if sum(peaks) < cut:
            return f"(.leaf {peaks[0]} {peaks[1]} {peaks[2]})"
        choices = []
        for i in range(3):
            l = G[i - 1]
            r = G[i]
            lm = l[0][0]
            rm = r[0][0]
            L = {j for v, _, j in l if v == lm}
            R = {j for v, j, _ in r if v == rm}
            if L & R:
                continue
            W = L | {
                x
                for x in range(25)
                if max((v for v, _, j in l if j == x), default=-99)
                >= max((v for v, j, _ in r if j == x), default=-99)
            }
            W = (W - R) | L
            s1 = max((v for v, j, _ in r if j in W), default=0)
            s2 = max((v for v, _, j in l if j not in W), default=0)
            choices.append((rm + lm - s1 - s2, i, W))
        if choices:
            _, i, W = max(choices)
        else:
            i = max(range(3), key=lambda i: len({g[1] for g in G[i]}))
            W = {G[i][0][1]}
        args = []
        for v in (True, False):
            H = G[i:] + G[:i]
            H[0] = [z for z in H[0] if (z[1] in W) == v]
            H[2] = [z for z in H[2] if (z[2] in W) == v]
            args.append(branch(H, cut))
        return (
            "(.rotate " * i
            + f"(.split {sum(1 << x for x in W)} {args[0]} {args[1]})"
            + ")" * i
        )

    roots = sorted({min(s.orbit(f), key=code) for f in t})
    entries = []
    for f in roots:
        m = sum(f)
        trees = [
            branch([graph(m, a, e) for e in s.edges(f)], 2 * (43 - m - a))
            for a in range(5)
        ]
        entries.append(f"⟨{code(f)},[" + ",".join(trees) + "]⟩")
    print("roots", len(roots))
    indices = []
    for start in range(0, len(entries), 80):
        with (target / f"GeoActualBatch{start}.lean").open("w") as out:
            print(
                """import TetraStereo.Combinatorics.GeoActualData

namespace Zakharov.Actual
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
""",
                file=out,
            )
            for i in range(start, min(start + 80, len(entries)), 4):
                indices.append(i)
                print(
                    f"def block{i} : List Entry :=\n  ["
                    + ",\n   ".join(entries[i : i + 4])
                    + "]",
                    file=out,
                )
                print(
                    f"theorem check{i} : block{i}.all valid = true := by decide +kernel\n",
                    file=out,
                )
            print("end Zakharov.Actual", file=out)
    with (target / "GeoActualAll.lean").open("w") as out:
        for n in range(0, len(entries), 80):
            print(f"import TetraStereo.Combinatorics.GeoActualBatch{n}", file=out)
        print(
            """
namespace Zakharov.Actual
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
def batches : List (List Entry) := ["""
            + ",".join(f"block{i}" for i in indices)
            + """]

theorem passed : batches.all (fun rs => rs.all valid) = true := by
  simp only [batches,List.all_cons,List.all_nil,"""
            + ",".join(f"check{i}" for i in indices)
            + """,Bool.and_self]

assert_kernel_only passed
end Zakharov.Actual""",
            file=out,
        )


if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
