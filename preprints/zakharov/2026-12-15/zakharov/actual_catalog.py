"""Check that every lifted row and its orientation is represented."""

import sys
from pathlib import Path

import check_spokes as s
from generate_face import code

t = s.load_tables(Path(sys.argv[1]))
roots = sorted({min(s.orbit(f), key=code) for f in t})


def book(rows):
    if len(rows) == 1:
        return f"(.tip {code(rows[0])})"
    m = len(rows) // 2
    return f"(.pair {code(rows[m][::-1])} {book(rows[:m])}\n  {book(rows[m:])})"


print(
    """import TetraStereo.Combinatorics.GeoActualData
import TetraStereo.Combinatorics.GeoTenSearch
import TetraStereo.Combinatorics.GeoFaceLift

/-! Every raw lift row supplies the required side bit and has an
orientation represented in the decision trees. -/
namespace Zakharov.Actual
open Face

def registry : Ten.Book :=
  """
    + book(roots)
    + """

def rev (f : Facet) := f.C + 5*(f.CB + 5*(f.CA + 5*(f.BC + 5*(f.O + 5*(f.AC +
  5*(f.B + 5*(f.BA + 5*(f.AB + 5*f.A))))))))

def cand (f : Facet) :=
  registry.lookup (rev (Facet.read (f.orientations.foldl (fun k g => min k g.code) f.code)))

def mask (f : Facet) :=
  if f.mass == 19 then high19 (f.edge.key f.C) else word20 (f.edge.key f.C)

def accept (k : ℕ) :=
  let f := Facet.read k
  (f.mass == 19 || f.mass == 20) &&
    (mask f).testBit (pos f.x f.y f.O) &&
    f.orientations.any (fun g => g.code == cand f)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
"""
)
for j in range(94):
    print(f"theorem accept{j} : raw{j}.all accept = true := by decide +kernel")
print(
    """
theorem catalog : inputs.all (fun l => l.all accept) = true := by
  simp only [inputs,List.all_cons,List.all_nil,"""
    + ",".join(f"accept{j}" for j in range(94))
    + """,Bool.and_self]

assert_kernel_only catalog
end Zakharov.Actual"""
)
