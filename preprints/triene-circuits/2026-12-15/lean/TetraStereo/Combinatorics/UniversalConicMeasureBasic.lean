import TetraStereo.Combinatorics.UniversalFiberSensors

/-! # Reading a squared projection with two registered tests

The paired sensors have exchanged axis and signed carrier. Their two
active bounds use the same real parameter. The spare upper bound is
automatic for a unit normal, and a zero carrier margin still requires
strictly positive signed projection.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Measure
open HexagonStrip FM Pose.Relax
open scoped InnerProductSpace
noncomputable section

def fixed (q : ℚ) : Dial 6 := ⟨q,fun _ => 0⟩
def dial (j : Fin 6) : Dial 6 := ⟨0,fun i => if i = j then 1 else 0⟩

def pair (k n : Q) (j : Fin 6) : List (Sensor 6) :=
  [⟨⟨k,fun _ => n⟩,fixed 1,dial j,false⟩,⟨⟨n,fun _ => k⟩,dial j,fixed 0,false⟩]

theorem fixed_eval (q : ℚ) (z : Fin 6 → ℝ) : (fixed q).atPoint z = (q : ℝ) := by
  simp [fixed,Dial.atPoint]

theorem dial_eval (j : Fin 6) (z : Fin 6 → ℝ) : (dial j).atPoint z = z j := by
  simp [dial,Dial.atPoint,apply_ite,ite_mul]

theorem projection_bound (n m : V) (hm : ‖m‖^2 = 1) : ⟪n,m⟫_ℝ^2 ≤ ‖n‖^2 := by
  have a := abs_real_inner_le_norm n m
  have e := pow_le_pow_left₀ (abs_nonneg _) a 2
  simpa only [sq_abs,mul_pow,hm,mul_one] using e

private theorem pos_ne {n m : V} (p : 0 < ⟪m,n⟫_ℝ) : n ≠ 0 := by
  intro e
  rw [e,inner_zero_right] at p
  exact lt_irrefl _ p

theorem paired (k n m : V) (t : ℝ) :
    (Accepts k (fun _ => n) m 1 t false ∧ Accepts n (fun _ => k) m t 0 false) ↔
      ‖m‖^2 = 1 ∧ 0 < ⟪m,k⟫_ℝ ∧ 0 < ⟪m,n⟫_ℝ ∧ t = ⟪m,n⟫_ℝ^2 / ‖n‖^2 := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨p,l⟩ := a.2.2.2 0
    have u := b.2.2.1
    rw [real_inner_comm] at u
    exact ⟨a.2.1,(b.2.2.2 0).1,p,(eq_div_iff (pow_ne_zero 2
      (norm_ne_zero_iff.mpr b.1))).mpr (le_antisymm l u)⟩
  rintro ⟨hm,pk,pn,rfl⟩
  have e := div_mul_cancel₀ (⟪m,n⟫_ℝ^2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr (pos_ne pn)))
  refine ⟨⟨pos_ne pk,hm,by rw [one_mul]; exact projection_bound _ _ hm,
      fun _ => ⟨pn,e.le⟩⟩,⟨pos_ne pn,hm,?_,fun _ => ⟨pk,?_⟩⟩⟩
  · rw [real_inner_comm]
    exact e.ge
  simp [sq_nonneg]

theorem pair_iff (k n : Q) (j : Fin 6) (m : V) (z : Fin 6 → ℝ) :
    (∀ s ∈ pair k n j, s.read m z) ↔
      ‖m‖^2 = 1 ∧ 0 < ⟪m,lift k⟫_ℝ ∧ 0 < ⟪m,lift n⟫_ℝ ∧
      z j = ⟪m,lift n⟫_ℝ^2 / ‖lift n‖^2 := by
  simp only [pair,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Sensor.read,fixed_eval,dial_eval,Rat.cast_zero,Rat.cast_one]
  exact paired (lift k) (lift n) m (z j)

assert_kernel_only projection_bound
assert_kernel_only paired
assert_kernel_only pair_iff
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Measure
