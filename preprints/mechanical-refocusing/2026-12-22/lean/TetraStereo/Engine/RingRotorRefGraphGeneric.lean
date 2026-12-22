import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphForm

/-! # Simultaneous genericity over all directions, all modes, and countably many ratios -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}
variable {Y ι : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
variable {p : ι → Stretch} {Ω : Type}
variable {C : ι → Y →L[ℝ] Y}

namespace Generic
variable {d v x y : X} {K : X →ₗ[ℝ] X} {ρ a t : ℝ}

open MeasureTheory
variable (D : ι → X)

/-- Each nonzero mode sees every member of the frame. -/
def Visible (k : ι → ℝ) (v : X) : Prop :=
  ∀ a : ℝ, a ≠ 0 → ∀ x : X, x ≠ 0 → form D k x = a • x → ⟪v,x⟫_ℝ ≠ 0

def Connected : Prop :=
  ∀ i j, Relation.ReflTransGen (fun u v => ⟪D v,D u⟫_ℝ ≠ 0) i j

def Separated (k : ι → ℝ) (S : Set ℝ) : Prop :=
  ∀ ρ ∈ S, ρ ≠ 0 → ρ ≠ 1 → ∀ a : ℝ, a ≠ 0 → ∀ x y : X,
    x ≠ 0 → y ≠ 0 → form D k x = a • x → form D k y ≠ (ρ*a) • y

omit [FiniteDimensional ℝ X] in
theorem seed {k : ι → ℝ} (ha : a ≠ 0) (hx : x ≠ 0) (he : form D k x = a • x) :
    ∃ i, ⟪D i,x⟫_ℝ ≠ 0 := by
  by_contra! no
  rw [form_apply] at he
  simp only [no,mul_zero,zero_smul,Finset.sum_const_zero] at he
  exact (smul_ne_zero ha hx) he.symm

omit [FiniteDimensional ℝ X] in
theorem rescale {k : ι → ℝ} (he : form D k x = a • x) (t : ℝ) :
    form D k (t • x) = a • (t • x) := by rw [map_smul,he,smul_comm]

variable (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NoAtoms (μ i)]

theorem transfer (i : ι) (v : X) :
    ∀ᵐ k ∂Measure.pi μ, ⟪v,D i⟫_ℝ ≠ 0 → ∀ a : ℝ, ∀ x : X, form D k x = a • x →
      ⟪D i,x⟫_ℝ ≠ 0 → ⟪v,x⟫_ℝ ≠ 0 := by
  by_cases hv : ⟪v,D i⟫_ℝ ≠ 0
  · filter_upwards [misses D μ i hv] with k hk
    intro _ a x e ne he
    apply hk a ((⟪D i,x⟫_ℝ)⁻¹ • x) (by rw [real_inner_smul_right,inv_mul_cancel₀ ne])
      (rescale D e _)
    rw [real_inner_smul_right,he,mul_zero]
  exact Eventually.of_forall fun _ h => (hv h).elim

theorem visible (hc : Connected D) :
    ∀ᵐ k ∂Measure.pi μ, ∀ i, Visible D k (D i) := by
  have all := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => transfer D μ i (D j)
  filter_upwards [all] with k hk
  intro j a ha x hx he
  obtain ⟨i,hi⟩ := seed D ha hx he
  induction hc i j with
  | refl => exact hi
  | @tail u v _ h ih => exact hk u v h a x he ih

theorem test (hc : Connected D) (hv : ∃ i, ⟪v,D i⟫_ℝ ≠ 0) :
    ∀ᵐ k ∂Measure.pi μ, Visible D k v := by
  obtain ⟨i,hi⟩ := hv
  filter_upwards [visible D μ hc,transfer D μ i v] with k hk ht
  exact fun a ha x hx e => ht hi a x e (hk i a ha x hx e)

theorem separated (hc : Connected D) (S : Set ℝ) (hs : S.Countable) :
    ∀ᵐ k ∂Measure.pi μ, Separated D k S := by
  have ht (ρ : ℝ) : ∀ᵐ k ∂Measure.pi μ, ρ ≠ 0 → ρ ≠ 1 →
      ∀ a : ℝ, a ≠ 0 → ∀ x y : X, x ≠ 0 → y ≠ 0 →
        form D k x = a • x → form D k y ≠ (ρ*a) • y := by
    by_cases hρ : ρ ≠ 0
    · by_cases hn : ρ ≠ 1
      · filter_upwards [visible D μ hc,ae_all_iff.mpr (fun i => ratio D μ i hρ hn)] with k hk hr
        intro _ _ a ha x y hx hy ex ey
        obtain ⟨i,hi⟩ := seed D ha hx ex
        have hj := hk i _ (mul_ne_zero hρ ha) y hy ey
        exact hr i a ((⟪D i,x⟫_ℝ)⁻¹ • x) ((⟪D i,y⟫_ℝ)⁻¹ • y)
          (by rw [real_inner_smul_right,inv_mul_cancel₀ hi])
          (by rw [real_inner_smul_right,inv_mul_cancel₀ hj])
          (rescale D ex _) (rescale D ey _)
      exact Eventually.of_forall fun _ _ h => (hn h).elim
    exact Eventually.of_forall fun _ h => (hρ h).elim
  exact (ae_ball_iff hs).mpr fun ρ _ => ht ρ

assert_kernel_only Visible
assert_kernel_only Connected
assert_kernel_only Separated
assert_kernel_only seed
assert_kernel_only rescale
assert_kernel_only transfer
assert_kernel_only visible
assert_kernel_only test
assert_kernel_only separated
end Generic
end TetraStereo.Engine.RingSaddle.Passage
end
