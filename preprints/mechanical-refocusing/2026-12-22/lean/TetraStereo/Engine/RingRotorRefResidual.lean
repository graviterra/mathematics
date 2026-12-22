import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRingGerm

/-!
# Only a linear ambiguity survives between two split forces
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

variable {P B₀ : X →L[ℝ] X} {j c : ℝ}


omit [FiniteDimensional ℝ X] in
/-- Along hidden directions the nonlinear remainder of the force is
orthogonal at every position. -/
theorem residual_normal (r : Split F U A T) (ht : h ∈ L) (hn : h ≠ 0)
    (hd : d ∈ quiet A T L) (x : X) : ⟪d,F x-A x⟫_ℝ = 0 := by
  have e : ⟪A d,x⟫_ℝ = ⟪d,A x⟫_ℝ := r.symm _ _
  rw [inner_sub_right,r.project d (quiet_dark ht hn hd),e,sub_self]

omit [FiniteDimensional ℝ X] in
theorem bounded_slope (o : Offset F A b) (p : Offset G P c)
    (hd : ∀ y, ⟪F y-G y,d⟫_ℝ = 0) (x : X) : ⟪A x-P x,d⟫_ℝ = 0 := by
  by_contra hn
  let s := ((b+c)*‖d‖+1)/⟪A x-P x,d⟫_ℝ
  have h1 : ‖(A (s • x)-P (s • x))-(F (s • x)-G (s • x))‖ ≤ b+c := by
    rw [sub_sub_sub_comm]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev];exact o.bound _
    · rw [norm_sub_rev];exact p.bound _
  have he := (abs_real_inner_le_norm _ d).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg d))
  rw [inner_sub_left,hd,sub_zero,map_smul,map_smul,← smul_sub,real_inner_smul_left,
    show s * ⟪A x-P x,d⟫_ℝ = (b+c)*‖d‖+1 from div_mul_cancel₀ _ hn] at he
  linarith [(le_abs_self _).trans he]

omit [FiniteDimensional ℝ X] in
theorem same_nonlinearity (r : Split F U A T) (s : Split G V P B₀)
    (ht : h ∈ L) (hn : h ≠ 0) (hj : j ∈ M) (hm : j ≠ 0)
    (he : ∀ y, F y-G y ∈ quiet A T L)
    (hg : ∀ y, G y-F y ∈ quiet P B₀ M) (x : X) :
    F x - A x = G x - P x := by
  obtain ⟨_,_,_,o,_⟩ := r.tail
  obtain ⟨_,_,_,p,_⟩ := s.tail
  let e := (F x - A x) - (G x - P x)
  have hu (y : X) : ⟪F y-G y,e⟫_ℝ = 0 := by
    have hv := residual_normal s hj hm (hg y) x
    rw [← neg_sub,inner_neg_left,neg_eq_zero] at hv
    unfold e
    rw [inner_sub_right,residual_normal r ht hn (he y),hv,sub_zero]
  have hz : ⟪e,e⟫_ℝ = 0 := by
    have eq : e = F x - G x - (A x - P x) := sub_sub_sub_comm _ _ _ _
    exact (congrArg (fun d => ⟪d,e⟫_ℝ) eq).trans (by
      rw [inner_sub_left,hu,bounded_slope o p hu,sub_zero])
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

assert_kernel_only residual_normal
assert_kernel_only bounded_slope
assert_kernel_only same_nonlinearity

end TetraStereo.Engine.RingSaddle.Passage
end
