import TetraStereo.Combinatorics.UniversalMolSpatialPort
import TetraStereo.Combinatorics.UniversalMolSpatialAxisSign

/-! # Orientation of a spatial hinge chain

The direction registration contributes a reflection exactly when the
displacements differ. A second, variable reflection always acts and an
optional third one acts according to the chosen branch. Their net effect
on a frame is a computable parity independent of all real parameters.

All four points of a frame must travel along the same chain. No claim
about moments spanning independently moving fragments follows from this.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
open HexagonStrip Five

namespace Port
variable (P : Port)

/-- True when this branch reverses orientation. -/
def flip (bit : Bool) : Bool := bit ^^ decide (P.u = P.d)

theorem act_det (h : P.Ready) (bit : Bool) (t : ℝ) (o x y z : V) :
    let H := P.act bit t
    det (H x - H o) (H y - H o) (H z - H o) =
      if P.flip bit then -det (x-o) (y-o) (z-o) else det (x-o) (y-o) (z-o) := by
  obtain ⟨ha,hb,_,_,ab⟩ := basis_ok P.d h
  have r := registered_det ha hb ab t bit (xyz (P.u-P.d)) (x-o) (y-o) (z-o)
  cases bit <;>
    simpa only [act,flip,add_sub_add_right_eq_sub,← refl_sub,sub_sub_sub_cancel_right,
      Bool.false_eq_true,if_false,if_true,xyz_zero,sub_eq_zero] using r

end Port

variable {J : Type*}

/-- Fold in the same order as the geometric transformations, including
every occurrence when the path revisits a hinge. -/
def parity (p : J → Port) (bit : J → Bool) (js : List J) : Bool :=
  js.foldr (fun j z => (p j).flip (bit j) ^^ z) false

theorem chain_det (p : J → Port) (bit : J → Bool) (t : J → ℝ) (js : List J)
    (h : ∀ j ∈ js, (p j).Ready) (o x y z : V) :
    let H := fun x : V => js.foldr (fun j z => (p j).act (bit j) (t j) z) x
    det (H x - H o) (H y - H o) (H z - H o) =
      if parity p bit js then -det (x-o) (y-o) (z-o) else det (x-o) (y-o) (z-o) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have step := (p j).act_det (h j (by simp)) (bit j) (t j)
    have rest := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    dsimp only [List.foldr_cons] at step rest ⊢
    rw [step,rest]
    change _ = if (p j).flip (bit j) ^^ parity p bit js then _ else _
    cases (p j).flip (bit j) <;> cases parity p bit js <;> simp

theorem chain_det_iff (p : J → Port) (bit : J → Bool) (t : J → ℝ) (js : List J)
    (h : ∀ j ∈ js, (p j).Ready) (o x y z : V)
    (nz : det (x-o) (y-o) (z-o) ≠ 0) :
    let H := fun x : V => js.foldr (fun j z => (p j).act (bit j) (t j) z) x
    det (H x - H o) (H y - H o) (H z - H o) = -det (x-o) (y-o) (z-o) ↔
      parity p bit js = true := by
  dsimp only
  rw [chain_det p bit t js h o x y z]
  cases parity p bit js
  · simp only [Bool.false_eq_true,if_false,iff_false]
    intro e
    exact nz (by linarith only [e])
  · simp

assert_kernel_only Port.act_det
assert_kernel_only chain_det
assert_kernel_only chain_det_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Hinge
