import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefOrderTerms

/-!
# Homogeneity and the visible linearization

The recurrence of scaled odd remainders determines both the scaling law
of each coefficient and the first variation.  No extra homogeneity or
simultaneous spectral hypothesis is needed for a radial test.
-/
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology ContDiff
open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F G : X → X} {U V : X → ℝ} {W : Submodule ℝ X} {D : ℕ → ℝ → X → X}

omit [InnerProductSpace ℝ X] in
private theorem extend_puncture {f g : ℝ → X} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ s : ℝ, s ≠ 0 → f s = g s) : ∀ s, f s = g s := by
  intro s
  by_cases hs : s = 0
  · subst s
    exact tendsto_nhds_unique (hf.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
      ((hg.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto.congr'
        (eventually_mem_nhdsWithin.mono fun s h => (he s h).symm))
  exact he s hs

theorem order_rescale
    (hd : ∀ i, ContDiff ℝ 1 (Function.uncurry (D i)))
    (he : ∀ s x, F (s • x) - G (s • x) = s • D 0 s x)
    (hs : ∀ i s x, D i s x = D i 0 x + s^2 • D (i+1) s x)
    (i : ℕ) (u : ℝ) (x : X) :
    ∀ s : ℝ, D i s (u • x) = u^(2*i+1) • D i (s*u) x := by
  have lhs (j : ℕ) : Continuous (fun s => D j s (u • x)) :=
    (hd j).continuous.comp (continuous_id'.prodMk continuous_const)
  have rhs (j : ℕ) : Continuous (fun s : ℝ => u^(2*j+1) • D j (s*u) x) :=
    continuous_const.smul ((hd j).continuous.comp
      ((continuous_id'.mul continuous_const).prodMk continuous_const))
  induction i with
  | zero =>
    apply extend_puncture (lhs _) (rhs _)
    intro s sn
    apply (smul_right_injective X sn)
    dsimp only
    rw [← he, smul_smul, he, Nat.mul_zero, Nat.zero_add, pow_one, smul_smul]
  | succ i ih =>
    apply extend_puncture (lhs _) (rhs _)
    intro s sn
    have z := ih 0
    rw [zero_mul] at z
    have eq := ih s
    rw [hs i s, hs i (s*u), z, smul_add, add_right_inj, smul_smul,
      show u^(2*i+1)*(s*u)^2 = s^2 * u^(2*(i+1)+1) by ring, mul_smul] at eq
    exact smul_right_injective X (pow_ne_zero 2 sn) eq

theorem order_homogeneous
    (hd : ∀ i, ContDiff ℝ 1 (Function.uncurry (D i)))
    (he : ∀ s x, F (s • x) - G (s • x) = s • D 0 s x)
    (hs : ∀ i s x, D i s x = D i 0 x + s^2 • D (i+1) s x)
    (i : ℕ) (u : ℝ) (x : X) :
    D i 0 (u • x) = u^(2*i+1) • D i 0 x := by
  simpa only [zero_mul] using order_rescale hd he hs i u x 0

theorem order_linear
    (af : ContDiff ℝ 1 F) (ag : ContDiff ℝ 1 G)
    (hd : ∀ i, ContDiff ℝ 1 (Function.uncurry (D i)))
    (he : ∀ s x, F (s • x) - G (s • x) = s • D 0 s x) (x : X) :
    fderiv ℝ F 0 x - fderiv ℝ G 0 x = D 0 0 x := by
  have hf : F 0 - G 0 = 0 := by simpa using he 0 0
  have a : HasDerivAt (fun s : ℝ => F (s • x) - G (s • x)) (D 0 0 x) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Continuous (fun s : ℝ => D 0 s x) :=
      (hd 0).continuous.comp (continuous_id'.prodMk continuous_const)
    apply (h.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have sn : s ≠ 0 := hs
    rw [zero_add,zero_smul,hf,sub_zero,he,inv_smul_smul₀ sn]
  have hx : HasDerivAt (fun s : ℝ => s • x) x 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const x
  exact (((af.differentiable one_ne_zero 0).hasFDerivAt.comp_hasDerivAt_of_eq 0 hx
    (by simp)).sub ((ag.differentiable one_ne_zero 0).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hx (by simp))).unique a

theorem order_linear_orthogonal
    (hf : Work F U) (hg : Work G V) (af : ContDiff ℝ 1 F) (ag : ContDiff ℝ 1 G)
    (hd : ∀ i, ContDiff ℝ 1 (Function.uncurry (D i)))
    (he : ∀ s x, F (s • x) - G (s • x) = s • D 0 s x)
    (hw : ∀ x, D 0 0 x ∈ W) (z : X) (hz : z ∈ Wᗮ) :
    fderiv ℝ F 0 z = fderiv ℝ G 0 z := by
  have a : ∀ x, ⟪fderiv ℝ F 0 z - fderiv ℝ G 0 z,x⟫_ℝ = 0 := by
    intro x
    have f : ⟪fderiv ℝ F 0 z,x⟫_ℝ = ⟪z,fderiv ℝ F 0 x⟫_ℝ :=
      derivative_symmetric hf af rfl z x
    have g : ⟪fderiv ℝ G 0 z,x⟫_ℝ = ⟪z,fderiv ℝ G 0 x⟫_ℝ :=
      derivative_symmetric hg ag rfl z x
    rw [inner_sub_left, f, g, ← inner_sub_right, order_linear af ag hd he, real_inner_comm]
    exact hz _ (hw x)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (a _))

assert_kernel_only order_rescale
assert_kernel_only order_homogeneous
assert_kernel_only order_linear
assert_kernel_only order_linear_orthogonal

end TetraStereo.Engine.RingSaddle.Passage
end
