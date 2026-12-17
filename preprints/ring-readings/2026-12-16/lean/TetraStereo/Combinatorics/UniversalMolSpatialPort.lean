import TetraStereo.Combinatorics.UniversalMolSpatialHom
import TetraStereo.Combinatorics.UniversalMolSpatialNormal
import TetraStereo.Combinatorics.UniversalMolSpatialCompact

/-! # Aligning two occurrences of a directed bond

Translate the two origins to zero, register the displacement vectors by
one fixed reflection, then use the full stabilizer of the target vector.
Even coincident displacement vectors admit the same formula.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open Universal HexagonStrip Five
open scoped InnerProductSpace

structure Port where
  src : Point
  dst : Point
  u : Point
  d : Point

namespace Port
variable (P : Port)

def Ready := xyz P.d ≠ 0

noncomputable def act (bit : Bool) (t : ℝ) (x : V) :=
  let a := xyz (normalA P.d)
  let b := xyz (normalB P.d)
  let z := refl (xyz (P.u - P.d)) (x - xyz P.src)
  refl (pencil a b t) (if bit then refl a z else z) + xyz P.dst

theorem act_dist (bit : Bool) (t : ℝ) (x y : V) :
    ‖P.act bit t x - P.act bit t y‖^2 = ‖x-y‖^2 := by
  cases bit <;> simp [act,add_sub_add_right_eq_sub,refl_dist,sub_sub_sub_cancel_right]

theorem complete (h : P.Ready) (F : V → V)
    (iso : ∀ x y, ‖F x - F y‖^2 = ‖x-y‖^2)
    (origin : F (xyz P.src) = xyz P.dst)
    (anchor : F (xyz P.u + xyz P.src) = xyz P.d + xyz P.dst) :
    ∃ t : ℝ, t ∈ Set.Ico (-1:ℝ) 1 ∧ ∃ bit : Bool, ∀ x, F x = P.act bit t x := by
  let r := xyz (P.u - P.d)
  have send : refl r (xyz P.u) = xyz P.d := by
    have eq := iso (xyz P.u + xyz P.src) (xyz P.src)
    rw [anchor,origin,add_sub_cancel_right,add_sub_cancel_right] at eq
    dsimp only [r]
    rw [xyz_sub]
    exact refl_send _ _ eq.symm
  let G := fun x : V => F (refl r x + xyz P.src) - xyz P.dst
  have g0 : G 0 = 0 := by simp [G,refl,origin]
  have gd : G (xyz P.d) = xyz P.d := by
    dsimp only [G]
    rw [← send,refl_refl,anchor,add_sub_cancel_right,send]
  have dist (x y : V) : ‖G x-G y‖^2 = ‖x-y‖^2 := by
    dsimp only [G]
    rw [sub_sub_sub_cancel_right,iso,add_sub_add_right_eq_sub,refl_dist]
  have len (x : V) : ‖G x‖^2 = ‖x‖^2 := by simpa [g0] using dist x 0
  have inner (x y : V) : ⟪G x,G y⟫_ℝ = ⟪x,y⟫_ℝ := by
    have e := dist x y
    rw [norm_sub_sq_real (G x) (G y),norm_sub_sq_real x y,len,len] at e
    linarith
  obtain ⟨ha,hb,da,db,ab⟩ := basis_ok P.d h
  obtain ⟨t,ht,bit,eq⟩ := axis_half h ha hb da db ab G inner gd
  refine ⟨t,ht,bit,fun x => ?_⟩
  have e := eq (refl r (x - xyz P.src))
  dsimp only [G] at e
  rw [refl_refl,sub_add_cancel] at e
  exact sub_eq_iff_eq_add.mp e

def term {α : Type} (bit : Bool) (t : Expr α) (x : Hom α) : Hom α :=
  let a := normalA P.d
  let b := normalB P.d
  let z := (x.shift (-P.src)).fixed (P.u-P.d)
  ((if bit then z.fixed a else z).reflect (Hom.direction a b t)).shift P.dst

theorem term_out {α : Type} {ρ : α → ℝ} {x : Hom α} {v : V}
    (h : P.Ready) (bit : Bool) (t : Expr α) (s : Hom.Represents ρ x v) :
    Hom.Represents ρ (P.term bit t x) (P.act bit (t.eval ρ) v) := by
  have neg : xyz (-P.src) = -xyz P.src := by ext i; simp [xyz]
  have start := (s.shift (-P.src)).fixed (P.u-P.d)
  rw [neg,← sub_eq_add_neg] at start
  obtain ⟨ha,hb,_,_,ab⟩ := basis_ok P.d h
  let n := Hom.direction (normalA P.d) (normalB P.d) t
  have ne : Vec.realize ρ n ≠ 0 := by
    dsimp only [n]
    rw [Hom.direction_out]
    exact pencil_ne_of_ortho _ _ ha hb ab _
  cases bit
  · have e := (start.reflect n ne).shift P.dst
    rw [show Vec.realize ρ n = _ from Hom.direction_out ρ _ _ t] at e
    exact e
  · have e := ((start.fixed (normalA P.d)).reflect n ne).shift P.dst
    rw [show Vec.realize ρ n = _ from Hom.direction_out ρ _ _ t] at e
    exact e

assert_kernel_only act_dist
assert_kernel_only complete
assert_kernel_only term_out
end Port
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
