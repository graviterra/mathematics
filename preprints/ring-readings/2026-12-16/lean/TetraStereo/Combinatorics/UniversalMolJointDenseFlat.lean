import TetraStereo.Combinatorics.UniversalAtlasDecision
import TetraStereo.Combinatorics.UniversalMolJointMotion

/-!
# A linear test for when inversion preserves a labelled pose

Pick a nonzero ray from the origin site, then a second ray defining
a plane. Each remaining ray gives one squared volume against this plane.
The two failed searches include the point and line cases. All tests use
rational operations on the given squared distance table.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
open HexagonStrip HexagonCage HexagonCage.Runtime Universal.Flip.Fan

open scoped InnerProductSpace

variable {n : ℕ} (o : Fin n) (D : Fin n → Fin n → ℚ)

/-- Squared length of a transverse normal. -/
def planeAreaSq (x y : Fin n) :=
  D x o * D y o - Atlas.qdot D x o y o ^ 2

def flatM : Meter Bool :=
  (tipIndicesM n).next fun xs =>
    (first xs fun x => unitOp (decide (0 < D x o))).next fun
    | none => unitOp true
    | some x =>
      (first xs fun y => unitOp (decide (0 < planeAreaSq o D x y))).next fun
      | none => unitOp true
      | some y => forAll xs fun z => unitOp
        (decide (Atlas.mixedQ D (x,o) (y,o) (z,o) (x,o) (y,o) (z,o) = 0))

theorem flatM_steps : (flatM o D).steps ≤ 7*n+7 := by
  simp only [flatM,Meter.next,tipIndicesM_out,tipIndicesM_steps,first,unitOp,cells_const,
    List.length_finRange,loop]
  split
  · dsimp only; omega
  split
  · dsimp only; omega
  simp only [forAll,cells_const,List.length_finRange,loop]
  omega

variable {D} {p : Fin n → V} (h : ∀ i j, ‖p i-p j‖^2 = (D i j : ℝ))

include h in
theorem planeAreaSq_real (x y : Fin n) :
    (planeAreaSq o D x y : ℝ) = Axis.g (p x-p o) (p y-p o) (p y-p o) := by
  rw [planeAreaSq,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Atlas.qdot_real h,Axis.g,
    real_inner_self_eq_norm_sq,h,h,sq]

private theorem inversion_iff (p : Fin n → V) :
    Proper p (-p) ↔ ∀ i j k, volumeAt o p i j k = 0 := by
  constructor
  · intro pr i j k
    have e := ((sameShape_iff o _ _).mpr pr).2 i j k
    rw [Atlas.volume_neg] at e
    linarith only [e]
  intro zeros
  apply (sameShape_iff o _ _).mp
  refine ⟨fun i j => (Atlas.neg_distance p i j).symm,?_⟩
  intro i j k
  rw [Atlas.volume_neg,zeros,neg_zero]

private theorem volume_zero (u : V) (hd : 0 < ‖u‖^2)
    (hx : ∀ i j, det u (p i-p o) (p j-p o) = 0) : Proper p (-p) := by
  rw [inversion_iff o]
  intro i j k
  apply (mul_eq_zero.mp (show ‖u‖^2 * volumeAt o p i j k = 0 from ?_)).resolve_left hd.ne'
  simp only [volumeAt,Axis.volume u,hx,mul_zero,add_zero]

include h in
theorem flatM_iff : (flatM o D).out = true ↔ Proper p (-p) := by
  let xs := List.finRange n
  simp only [flatM,Meter.next,tipIndicesM_out,first,unitOp]
  cases xTest : xs.find? (fun x => decide (0 < D x o)) with
  | none =>
    have zero (i : Fin n) : p i-p o = 0 := by
      have bound := List.find?_eq_none.mp xTest i (List.mem_finRange i)
      simp only [decide_eq_true_eq,not_lt] at bound
      have le : (D i o : ℝ) ≤ 0 := by exact_mod_cast bound
      rw [← h] at le
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _)))
    have pr : Proper p (-p) := by
      rw [inversion_iff o]
      simp [volumeAt,zero,det]
    exact iff_of_true rfl pr
  | some x =>
    have pos := List.find?_some xTest
    simp only [decide_eq_true_eq] at pos
    have hd : 0 < ‖p x-p o‖^2 := by rw [h]; exact_mod_cast pos
    have c := Axis.coherent (p x-p o) (fun i => p i-p o)
    dsimp only
    cases yTest : (List.finRange n).find? (fun y => decide (0 < planeAreaSq o D x y)) with
    | none =>
      have pr : Proper p (-p) := by
        apply volume_zero o _ hd
        intro i j
        have bound := List.find?_eq_none.mp yTest i (List.mem_finRange i)
        simp only [decide_eq_true_eq,not_lt] at bound
        have le : (planeAreaSq o D x i : ℝ) ≤ 0 := by exact_mod_cast bound
        rw [planeAreaSq_real o h] at le
        exact (c.flat hd i j (le_antisymm le (c.diag i))).2
      exact iff_of_true rfl pr
    | some y =>
      have posY := List.find?_some yTest
      simp only [decide_eq_true_eq] at posY
      have hh : 0 < (planeAreaSq o D x y : ℝ) := by exact_mod_cast posY
      rw [planeAreaSq_real o h] at hh
      have zero (r : ℚ) : r = 0 ↔ (r : ℝ) = 0 := by simp
      simp only [forAll,List.all_eq_true,List.mem_finRange,forall_const,
        decide_eq_true_eq,zero,Atlas.mixedQ_real h,mul_self_eq_zero]
      constructor
      · intro flat
        apply volume_zero o _ hd
        intro i j
        have e := ((c.row y hh).2 i j).2
        simpa only [flat,mul_zero,zero_mul,sub_zero,zero_div] using e
      intro pr z
      exact (inversion_iff o p).mp pr x y z

assert_kernel_only flatM_steps
assert_kernel_only planeAreaSq_real
assert_kernel_only flatM_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose
