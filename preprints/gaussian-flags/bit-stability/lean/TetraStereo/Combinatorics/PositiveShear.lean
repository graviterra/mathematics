import TetraStereo.Combinatorics.GridCubePad

/-! # A two-bit identity for unrelated charts

Write X and U for the positive readings of two different positions. The
partition tested by X xor U can be obtained by either of two shears.
One shear fixes U and the whole two-coordinate reading. The other leaves
all observations of coordinates outside U unchanged.
-/
namespace Graviterra.GridMetric
open SignedOrbit SignedSelection RankForcing RankForcing.Table Replication
  CubePaths BorrowedBit
noncomputable section
variable {S : Rules} (h : Output S) (u : Bool ↪ ℕ)
local notation "G" => realized S

namespace Shear

def changeBit (b : Bool) (x : Bits Bool) (i : Bool) :=
  if i = b then xor (x false) (x true) else x i

theorem twice (b : Bool) : Function.Involutive (changeBit b) := by
  intro x
  funext i
  cases b <;> cases i <;> cases a : x false <;> cases d : x true <;>
    simp [changeBit,a,d]

def swapBit (b : Bool) : Equiv.Perm (Bits Bool) :=
  ⟨changeBit b,changeBit b,twice b,twice b⟩

def move (u : Bool ↪ ℕ) (b : Bool) := lifted u (swapBit b)

theorem parity :
    rename (move u false) (mark (u false) true 0) =
      rename (move u true) (mark (u true) true 0) := by
  refine Label.ext rfl rfl (Setoid.ext fun x y => ?_)
  change (move u false).val.symm x (u false) = (move u false).val.symm y (u false) ↔
    (move u true).val.symm x (u true) = (move u true).val.symm y (u true)
  have get (b : Bool) (z : World) :
      (move u b).val.symm z (u b) = xor (z (u false)) (z (u true)) := by
    change (lifted u (swapBit b)).val z (u b) = _
    rw [lifted_at]
    exact if_pos rfl
  rw [get,get,get,get]

theorem off (x : World) {i : ℕ} (hi : i ≠ u true) :
    (move u true).val x i = x i := by
  by_cases e : i = u false
  · subst i
    rw [move,lifted_at]
    rfl
  exact lifted_out _ _ _ (by rintro (_|_) <;> exact Ne.symm (by assumption))

theorem both (p : Equiv.Perm (Bits Bool)) :
    relabel h (lifted u p)
        (plus (G) (wire h 1 (u true) true) (wire h 1 (u false) true)) =
      plus (G) (wire h 1 (u true) true) (wire h 1 (u false) true) := by
  have a := (family h u).constant calibrated_half p 1
  change onCube h u p ((standardFlat h u).read (fun _ => 1)) =
    (standardFlat h u).read (fun _ => 1) at a
  have t : (fun _ : Bool => (1 : ℝ)) = signed {true,false} true := by
    funext i
    cases i <;> simp [signed,indicator]
  have e : permutation p = p := Equiv.ext (permutation_apply p.bijective)
  rw [t,flat_insert h u true true (by simp),flat_single,onCube,e] at a
  exact a

theorem split :
    plus (G) (wire h 1 (u true) true) (wire h (move u true) (u true) true) =
    plus (G) (wire h 1 (u true) true) (wire h 1 (u false) true) := by
  have a := both h u (swapBit false)
  have e : rename (move u false) (mark (u true) true 0) = mark (u true) true 0 :=
    lifted_positive u _ true fun _ _ => Iff.rfl
  unfold relabel wire at a
  rw [act_add,rename_one,Equiv.Perm.one_apply,Equiv.Perm.one_apply,
    primitiveAct,primitiveAct] at a
  change plus (G) (wire h (move u false) (u true) true)
    (wire h (move u false) (u false) true) = _ at a
  unfold wire at *
  rw [e,parity] at a
  simpa only [rename_one,Equiv.Perm.one_apply] using a

#print axioms parity
#print axioms off
#print axioms both
#print axioms split
end Shear
end
end Graviterra.GridMetric
