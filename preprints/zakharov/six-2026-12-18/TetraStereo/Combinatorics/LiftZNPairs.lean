import TetraStereo.Combinatorics.LiftZNRows

/-! Ninety ordered pairs can extend to three nonconstant eligible rows.
The positive support still has to avoid the forbidden sites of all three rows. -/
namespace Zakharov.Family.LiftZ.Nineteen
open Eight Ten

def residual (r s : Q) : Q := (3-r.1-s.1,3-r.2.1-s.2.1,3-r.2.2.1-s.2.2.1,3-r.2.2.2-s.2.2.2)

def patterns0 : List (Q × Q) := [
  ((0,1,1,1),(1,0,1,1)),
  ((0,1,1,1),(1,1,0,1)),
  ((0,1,1,1),(1,1,1,0)),
  ((0,1,1,1),(2,1,1,2)),
  ((0,1,1,1),(2,1,2,1)),
  ((0,1,1,1),(2,2,1,1)),
  ((1,0,1,1),(0,1,1,1)),
  ((1,0,1,1),(1,1,0,1)),
  ((1,0,1,1),(1,1,1,0))]

def patterns1 : List (Q × Q) := [
  ((1,0,1,1),(1,2,1,2)),
  ((1,0,1,1),(1,2,2,1)),
  ((1,0,1,1),(2,2,1,1)),
  ((1,1,0,1),(0,1,1,1)),
  ((1,1,0,1),(1,0,1,1)),
  ((1,1,0,1),(1,1,1,0)),
  ((1,1,0,1),(1,1,2,2)),
  ((1,1,0,1),(1,2,2,1)),
  ((1,1,0,1),(2,1,2,1))]

def patterns2 : List (Q × Q) := [
  ((1,1,1,0),(0,1,1,1)),
  ((1,1,1,0),(1,0,1,1)),
  ((1,1,1,0),(1,1,0,1)),
  ((1,1,1,0),(1,1,2,2)),
  ((1,1,1,0),(1,2,1,2)),
  ((1,1,1,0),(2,1,1,2)),
  ((1,1,2,2),(1,1,0,1)),
  ((1,1,2,2),(1,1,1,0)),
  ((1,2,1,2),(1,0,1,1))]

def patterns3 : List (Q × Q) := [
  ((1,2,1,2),(1,1,1,0)),
  ((1,2,2,1),(1,0,1,1)),
  ((1,2,2,1),(1,1,0,1)),
  ((2,1,1,2),(0,1,1,1)),
  ((2,1,1,2),(1,1,1,0)),
  ((2,1,2,1),(0,1,1,1)),
  ((2,1,2,1),(1,1,0,1)),
  ((2,2,1,1),(0,1,1,1)),
  ((2,2,1,1),(1,0,1,1))]

def patterns4 : List (Q × Q) := [
  ((0,1,1,1),(1,1,1,2)),
  ((0,1,1,1),(2,1,1,0)),
  ((1,1,1,2),(0,1,1,1)),
  ((1,1,1,2),(2,1,1,0)),
  ((2,1,1,0),(0,1,1,1)),
  ((2,1,1,0),(1,1,1,2)),
  ((0,1,1,1),(1,1,2,1)),
  ((0,1,1,1),(2,1,0,1)),
  ((1,1,2,1),(0,1,1,1))]

def patterns5 : List (Q × Q) := [
  ((1,1,2,1),(2,1,0,1)),
  ((2,1,0,1),(0,1,1,1)),
  ((2,1,0,1),(1,1,2,1)),
  ((0,1,1,1),(1,2,1,1)),
  ((0,1,1,1),(2,0,1,1)),
  ((1,2,1,1),(0,1,1,1)),
  ((1,2,1,1),(2,0,1,1)),
  ((2,0,1,1),(0,1,1,1)),
  ((2,0,1,1),(1,2,1,1))]

def patterns6 : List (Q × Q) := [
  ((1,0,1,1),(1,1,2,1)),
  ((1,0,1,1),(1,2,0,1)),
  ((1,1,2,1),(1,0,1,1)),
  ((1,1,2,1),(1,2,0,1)),
  ((1,2,0,1),(1,0,1,1)),
  ((1,2,0,1),(1,1,2,1)),
  ((0,2,1,1),(1,0,1,1)),
  ((0,2,1,1),(2,1,1,1)),
  ((1,0,1,1),(0,2,1,1))]

def patterns7 : List (Q × Q) := [
  ((1,0,1,1),(2,1,1,1)),
  ((2,1,1,1),(0,2,1,1)),
  ((2,1,1,1),(1,0,1,1)),
  ((1,0,2,1),(1,1,0,1)),
  ((1,0,2,1),(1,2,1,1)),
  ((1,1,0,1),(1,0,2,1)),
  ((1,1,0,1),(1,2,1,1)),
  ((1,2,1,1),(1,0,2,1)),
  ((1,2,1,1),(1,1,0,1))]

def patterns8 : List (Q × Q) := [
  ((0,2,1,1),(1,0,2,1)),
  ((0,2,1,1),(2,1,0,1)),
  ((1,0,2,1),(0,2,1,1)),
  ((1,0,2,1),(2,1,0,1)),
  ((2,1,0,1),(0,2,1,1)),
  ((2,1,0,1),(1,0,2,1)),
  ((0,1,2,1),(1,1,0,1)),
  ((0,1,2,1),(2,1,1,1)),
  ((1,1,0,1),(0,1,2,1))]

def patterns9 : List (Q × Q) := [
  ((1,1,0,1),(2,1,1,1)),
  ((2,1,1,1),(0,1,2,1)),
  ((2,1,1,1),(1,1,0,1)),
  ((0,1,2,1),(1,2,0,1)),
  ((0,1,2,1),(2,0,1,1)),
  ((1,2,0,1),(0,1,2,1)),
  ((1,2,0,1),(2,0,1,1)),
  ((2,0,1,1),(0,1,2,1)),
  ((2,0,1,1),(1,2,0,1))]

def patterns := [patterns0,patterns1,patterns2,patterns3,patterns4,patterns5,patterns6,patterns7,patterns8,patterns9]

set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

theorem check_pairs : (eligible.all fun r => eligible.all fun s =>
    !eligible.contains (residual r s) || patterns.flatten.contains (r,s)) = true := by
  decide +kernel

theorem pair_mem {r s t : Q} (hr : r ∈ eligible) (hs : s ∈ eligible) (ht : t ∈ eligible)
    (h : adds r s t) : residual r s = t ∧ (r,s) ∈ patterns.flatten := by
  have p := List.all_eq_true.mp (List.all_eq_true.mp check_pairs _ hr) _ hs
  have eq : residual r s = t := by
    simp only [adds,Bool.and_eq_true,beq_iff_eq] at h
    unfold residual
    exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega)
      (Prod.ext (by dsimp; omega) (by dsimp; omega)))
  refine ⟨eq,?_⟩
  simpa only [eq,List.contains_iff_mem.mpr ht,Bool.not_true,Bool.false_or,List.contains_iff_mem] using p

assert_kernel_only pair_mem
end Zakharov.Family.LiftZ.Nineteen
