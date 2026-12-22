import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessAssemble

/-! # Recovery of all squared axial coordinates from positive powers -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

namespace Chart
variable {A : Matrix Ω Ω ℝ} {f : Ω → Ω → ℝ} {u : Ω → ℝ}

def system (T : Finset Ω) (f : Ω → Ω → ℝ) (u : Ω → ℝ) : Matrix Ω Ω ℝ :=
  Matrix.of fun x y => ∑ i ∈ T, u i * f i x * f i y

omit [DecidableEq Ω] in
theorem action (x : Ω → ℝ) :
    system T f u *ᵥ x = ∑ i ∈ T, (u i * (f i ⬝ᵥ x)) • f i := by
  funext a
  simp only [mulVec,dotProduct,system,of_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem powers (orth : ∀ i ∈ T, ∀ j ∈ T, f i ⬝ᵥ f j = if i = j then 1 else 0)
    (u : Ω → ℝ) (x : Ω → ℝ) (n : ℕ) :
    x ⬝ᵥ system T f u ^ (n+1) *ᵥ x =
      ∑ i ∈ T, (x ⬝ᵥ f i)^2 * u i * u i^n := by
  have pow (j : Ω) (hj : j ∈ T) (m : ℕ) :
      system T f u ^ m *ᵥ f j = u j ^ m • f j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,action,Finset.sum_eq_single_of_mem j hj]
      · rw [orth j hj j hj,if_pos rfl,mul_one,smul_smul,pow_succ]
      intro i hi he
      rw [orth i hi j hj,if_neg he,mul_zero,zero_smul]
  rw [pow_succ,← mulVec_mulVec,action,mulVec_sum,dotProduct_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mulVec_smul,pow i hi,dotProduct_smul,dotProduct_smul,dotProduct_comm (f i)]
  simp only [smul_eq_mul]
  ring

theorem vandermonde {c : Ω → ℝ} (hu : Function.Injective u)
    (he : ∀ p : Fin (Fintype.card Ω), ∑ i ∈ T, c i * u i ^ (p : ℕ) = 0) :
    ∀ i ∈ T, c i = 0 := by
  let e := Fintype.equivFin Ω
  let d (i : Ω) := if i ∈ T then c i else 0
  have nz := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := d ∘ e.symm)
    (hu.comp e.symm.injective) (fun p => by
      have z := he p
      have g := Equiv.sum_comp e.symm (fun i => d i * u i ^ (p : ℕ))
      simp only [d,ite_mul,zero_mul,← Finset.sum_filter] at g
      simpa [d,Function.comp_def,ite_mul,← Finset.sum_filter] using g.trans (by simpa using z))
  intro i hi
  simpa [d,hi] using congrFun nz (e i)

omit [Fintype Ω] in
theorem axis_off {h : ℝ} {i : Ω} (hi : i ∈ T) {x : Ω}
    (hx : x ∉ insert d T) : axis T d h i x = 0 := by
  have ex : x ≠ i := fun e => hx (e.symm ▸ Finset.mem_insert_of_mem hi)
  have dx : x ≠ d := fun e => hx (Finset.mem_insert.mpr (Or.inl e))
  simp [axis,Pi.single_apply,Finset.sum_apply,dx,ex,hx]

end Chart

theorem system_exists {h t : ℝ} (hd : d ∉ T) (cl : B.Clique (insert d T))
    (ht : B.same (insert d T) t) (u : Ω → ℝ) :
    ∃ w, B.block (insert d T) w = Chart.system T (Chart.axis T d h) u := by
  apply B.realize cl ht
  · intro i j
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  · intro i hi j
    exact Finset.sum_eq_zero fun k hk => by rw [Chart.axis_off hk hi,mul_zero,zero_mul]
  intro i
  unfold Chart.system
  simp only [of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [← Finset.mul_sum,← Finset.sum_subset (Finset.subset_univ (insert d T))
    (fun j _ hj => Chart.axis_off hk hj),Chart.axis_sum hd hk,mul_zero]

assert_kernel_only Chart.system
assert_kernel_only Chart.action
assert_kernel_only Chart.powers
assert_kernel_only Chart.vandermonde
assert_kernel_only Chart.axis_off
assert_kernel_only system_exists
end TetraStereo.Engine.RingSaddle.Passage.Network
end
