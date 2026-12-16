"""Translate the oriented lift rows into masks for Lean.
By default check_spokes.py and tables/ are next to this script.
"""
import argparse
import importlib.util
from collections import defaultdict
from pathlib import Path


def source():
    """Read only the requested checker, independent of the current directory."""
    parser = argparse.ArgumentParser()
    parser.add_argument("source", nargs="?", type=Path, default=Path(__file__).parent,
                        help="directory containing check_spokes.py and tables/")
    folder = parser.parse_args().source.resolve()
    checker = folder / "check_spokes.py"
    if not checker.is_file():
        parser.error(f"missing {checker}")
    spec = importlib.util.spec_from_file_location("check_spokes", checker)
    if spec is None or spec.loader is None:
        parser.error(f"cannot load {checker}")
    sp = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sp)
    return folder, sp


def code(row):
    return sum(t * 5**i for i, t in enumerate(row))


def emit(rows, key):
    if not rows:
        return "0"
    if len(rows) == 1:
        k, word = rows[0]
        return f"(if {key} == {k} then 0x{word:x} else 0)"
    mid = len(rows) // 2
    return (f"(if {key} < {rows[mid][0]} then\n "
            + emit(rows[:mid], key) + " else\n " + emit(rows[mid:], key) + ")")


def main():
    folder, sp = source()
    tables = sp.load_tables(folder / "tables")
    print("""import TetraStereo.Combinatorics.GeoFaceSmall

/-! Local lift rows, packed by base edge and apex. Each bit stores
the two spoke states and the center multiplicity. -/
namespace Zakharov.Face

def Side.key (e : Side) (a : ℕ) := e.w+5*e.u+25*e.p+125*e.v+625*a
""")
    for m in (19, 20):
        words = defaultdict(int)
        for f in tables:
            if sum(f) != m or not sp.anchor(f):
                continue
            key = code(f[:4] + (f[9],))
            i = 5 * f[4] + f[7]
            j = 5 * f[6] + f[8]
            words[key] |= 1 << (625 * f[5] + 25 * i + j)
        print(f"def word{m} (k : ℕ) : ℕ :=\n {emit(sorted(words.items()), 'k')}\n")
    print("""def large (m a : ℕ) (e : Side) :=
  let k := e.key a
  (word19 k <<< (625*(19-e.mass a))) |||
    (if m == 20 then word20 k <<< (625*(20-e.mass a)) else 0)

def possible (m a : ℕ) (e : Side) := small e a ||| large m a e

def digit (key i : ℕ) := key / 5^i % 5
def sideAB (k : ℕ) : Side := ⟨digit k 0,digit k 1,digit k 2,digit k 3⟩
def sideBC (k : ℕ) : Side := ⟨digit k 3,digit k 6,digit k 8,digit k 9⟩
def sideCA (k : ℕ) : Side := ⟨digit k 9,digit k 7,digit k 4,digit k 0⟩

end Zakharov.Face""")


if __name__ == "__main__":
    main()
