import TetraStereo.Combinatorics.CopyGrid
import TetraStereo.Combinatorics.TermReplication

/-! The general copy procedure agrees with the two-copy mesh on a pair
of axes, and a one-by-one independence box is ordinary intersection. -/
namespace Graviterra.CopyGrid
open RankForcing RankForcing.Table
variable {Λ : Type}

private theorem evalPair (A : Term.Test Λ) (X Y : Axis Λ) (p : ℚ) (m : ℕ) :
    Term.eval A (grid m [X,Y] p) = Term.eval A (rationalMesh X Y m p) := by
  have gate (s : ℚ) : pass 2 p s = sqrtGate p s := by
    apply Bool.eq_iff_iff.mpr
    rw [pass_iff, sqrtGate_iff]
    norm_num
  have le (z : RationalPoints.Rel A.V 1) :
      Term.eval A (grid m [X,Y] p) ≤ z ↔ Term.eval A (rationalMesh X Y m p) ≤ z := by
    simp only [grid,walk,rationalMesh,compileMesh,meshLe,List.length_cons,
      List.length_nil,zero_add,gate]
    refine forall_congr' fun i => imp_congr_right fun _ =>
      forall_congr' fun j => imp_congr_right fun _ => ?_
    split <;> simp [Term.eval]
  exact le_antisymm ((le _).mpr le_rfl) ((le _).mp le_rfl)

private theorem validLe (R : Term.Rules Λ Term.Valid) {a b : Term Λ 1}
    (h : Term.Valid a b) : interpret R a ≤ interpret R b := by
  rw [interpretLe,sub_eq_zero]
  exact le_antisymm (R.mono (fun A => by simp only [Term.eval]; exact le_inf le_rfl (h A)))
    (R.mono (fun A => by simp only [Term.eval]; exact inf_le_left))

theorem pair_eq (R : Term.Rules Λ Term.Valid) (X Y : Axis Λ) (p : ℚ) (m : ℕ) :
    interpret R (grid m [X,Y] p) = interpret R (rationalMesh X Y m p) :=
  le_antisymm (validLe R fun A => (evalPair A X Y p m).le)
    (validLe R fun A => (evalPair A X Y p m).ge)

private theorem boxOne {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a b : RationalPoints.Rel V 1) : boxSpace a b = a ⊓ b := by
  ext z
  rw [mem_boxSpace, Submodule.mem_inf]
  have col (j : Fin 1) : (fun i : Fin 1 => z (finProdFinEquiv (i,j))) = z :=
    funext fun i => congrArg z (Subsingleton.elim (α := Fin 1) _ _)
  have row (i : Fin 1) : (fun j : Fin 1 => z (finProdFinEquiv (i,j))) = z :=
    funext fun j => congrArg z (Subsingleton.elim (α := Fin 1) _ _)
  simp only [col,row,forall_const]

theorem scalarBox (R : Term.Rules Λ Term.Valid) (x y : Term Λ 1) :
    R.r ((Term.universal R).box x y) = R.r (.meet x y) := by
  let T := Term.universal R
  change T.r (T.box x y) = T.r (T.meet x y)
  apply T.congr
  rw [T.rawBox,T.rawMeet,boxOne]

#print axioms pair_eq
#print axioms scalarBox
end Graviterra.CopyGrid
