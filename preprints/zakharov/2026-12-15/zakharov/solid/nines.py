"""Certify the nine-site survivors and their three-site sum identities."""

import argparse
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

from gen import book, masks, proof, search


def survivors(case):
    n = len(case["points"])
    out = set()

    def visit(u, a, es):
        if u.bit_count() < 9:
            return
        es = [e for e in es if not e & ~u]
        forced = 0
        for e in es:
            rem = e & ~a
            if not rem:
                return
            if rem.bit_count() == 1:
                forced |= rem
        if forced:
            visit(u ^ forced, a, es)
            return
        if not es:
            if u.bit_count() != 9:
                raise ValueError("too many surviving sites")
            out.add(u)
            return
        scores = Counter()
        for e in es:
            rem = e & ~a
            while rem:
                b = rem & -rem
                scores[b] += 1
                rem ^= b
        b = max(scores, key=scores.get)
        visit(u ^ b, a, es)
        visit(u, a | b, es)

    visit((1 << n) - 1, 0, masks(case))
    return sorted(out)


def chosen(mask, n):
    return [i for i in range(n) if mask >> i & 1]


def triple(mask, points):
    inds = chosen(mask, len(points))

    def total(S):
        return tuple(sum(points[i][j] for i in S) for j in range(3))

    target = total(inds)
    return next(
        t for t in combinations(inds, 3) if tuple(3 * k for k in total(t)) == target
    )


def size(node):
    if node[0] == "split":
        return 1 + size(node[2]) + size(node[3])
    if node[0] == "force":
        return size(node[2])
    return 0


def write_case(out, i, case):
    points = case["points"]
    n = len(points)
    wins = survivors(case)
    extended = dict(case, blocks=case["blocks"] + [chosen(w, n) for w in wins])
    tree, stats = search(extended, cap=8, pack=True)
    print(i, len(wins), stats)
    edges = masks(extended)
    index = {e: j for j, e in enumerate(edges)}

    def emit(text):
        print(text, file=out)

    emit(f"""
def wins{i} : List ℕ := {wins}

def book{i} : Book := {book(edges, 0, len(edges))}

theorem catalog{i} : book{i}.edges = blocks{i} ++ wins{i} := by decide +kernel
""")

    def partial(tree, u, a, key):
        if size(tree) < 260:
            expr = proof(tree, index)
            tac = "decide +kernel"
        else:
            charges = []
            v = u
            while tree[0] == "force":
                for bit, e in tree[1]:
                    charges.append(index[e])
                    v ^= bit
                tree = tree[2]
            _, bit, left, right = tree
            j = bit.bit_length() - 1
            partial(left, v ^ bit, a, key + "L")
            partial(right, v, a | bit, key + "R")
            expr = f"(.split {j} part{key}L part{key}R)"
            steps = ""
            for adr in reversed(charges):
                expr = f"(.charge {adr} {expr})"
                steps += "\n  rw [Tree.check,Bool.and_eq_true]\n  refine ⟨by decide +kernel,?_⟩"
            tac = (
                f"unfold part{key}"
                + steps
                + f"\n  rw [Tree.check,Bool.and_eq_true]\n  exact ⟨done{key}L,done{key}R⟩"
            )
        emit(f"""def part{key} : Tree := {expr}

theorem done{key} : Tree.check {n} 8 book{i} {a} {u} 0 part{key} = true := by
  {tac}
""")

    partial(tree, (1 << n) - 1, 0, f"N{i}")
    emit(f"""theorem survives{i} {{s : ℕ}} (hs : s < 2^model{i}.length)
    (avoid : ∀ e ∈ blocks{i}, s &&& e ≠ e)
    (hn : Count model{i}.length s = 9) : s ∈ wins{i} := by
  have ok : verify {n} 8 (blocks{i} ++ wins{i}) ⟨book{i},partN{i}⟩ = true := by
    rw [verify,Bool.and_eq_true]
    exact ⟨beq_iff_eq.mpr catalog{i},doneN{i}⟩
  exact survives (n:={n}) (wins:=wins{i}) (fun _ => exclude ok) (by decide +kernel) hs avoid hn

theorem nine{i} {{s : ℕ}} (hs : s < 2^model{i}.length)
    (avoid : ∀ e ∈ blocks{i}, s &&& e ≠ e)
    (hn : Count model{i}.length s = 9) : NineSum model{i} s := by
  have h := survives{i} hs avoid hn""")
    if wins:
        emit(
            f"  simp only [wins{i},List.mem_cons,List.not_mem_nil,or_false] at h"
            if len(wins) > 1
            else f"  simp only [wins{i},List.mem_singleton] at h"
        )
        emit("  rcases h with " + "|".join(["rfl"] * len(wins)))
        for w in wins:
            a, b, c = triple(w, points)
            emit(
                f"  · exact ⟨{a},by decide +kernel,{b},by decide +kernel,{c},by decide +kernel,by decide +kernel⟩"
            )
    else:
        emit(f"  simp [wins{i}] at h")
    emit(f"\nassert_kernel_only nine{i}")


PARTS = {"A": [0, 1, 2, 4, 5, 6, 8], "B": [3, 10], "C": [7], "D": [9], "E": [11]}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("source", type=Path)
    p.add_argument("target", type=Path)
    args = p.parse_args()
    data = json.loads(args.source.read_text())
    for name, ids in PARTS.items():
        with (args.target / f"GeoTenNines{name}.lean").open("w") as out:
            print(
                """import TetraStereo.Combinatorics.GeoTenNinesCore
import TetraStereo.Combinatorics.GeoTenWitness

/-! Nine-site saturation certificates generated by nines.py. -/
namespace Zakharov.Ten
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000""",
                file=out,
            )
            for i in ids:
                write_case(out, i, data[i])
            print("end Zakharov.Ten", file=out)
    with (args.target / "GeoTenNines.lean").open("w") as out:
        for name in PARTS:
            print(f"import TetraStereo.Combinatorics.GeoTenNines{name}", file=out)


if __name__ == "__main__":
    main()
