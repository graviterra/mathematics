import TetraStereo.Combinatorics.ShortParityCube

/-! # A forty-two point lift with six independently chosen triangular fibers

Use the same triangle at all eight cube vertices. Two opposite face pairs
use shifted triangles with different marked vertices. The last pair uses
a reflected and doubled triangle. Coordinates are integral as written.
-/
namespace Zakharov.ParityCube
abbrev I := Fin 14 × Fin 3

def pos (i : I) : Ten.Point := sites.getD i.1.val 0
def a (i : I) := pos i 0
def b (i : I) := pos i 1
def c (i : I) := pos i 2

def u (i : I) : ℤ :=
  let s : ℤ := if i.2 = 1 then 2 else 0
  if i.1.val < 8 then s
  else if i.1 = 10 ∨ i.1 = 11 then 2 - 2*s
  else if i.1 = 13 then s+2 else s-1

def v (i : I) : ℤ :=
  let s : ℤ := if i.2 = 2 then 2 else 0
  if i.1.val < 8 then s
  else if i.1 = 10 ∨ i.1 = 11 then 2 - 2*s
  else if i.1 = 12 then s+2 else s-1

def X (i : I) : Fin 5 → ℤ := ![u i,v i,a i,b i,c i]

theorem card : Fintype.card I = 42 := by simp [I]

assert_kernel_only card
end Zakharov.ParityCube
