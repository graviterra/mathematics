import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefJetTest
import TetraStereo.Engine.RingRotorRefJetWeights

/-!
# All three low-order force differences are confined to the common resonant space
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

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {J : ι → X →L[ℝ] Y}
    {e f' : ι → Bond X Y} {I I' : Finset ι} {i : ι}
    {P : X →L[ℝ] X}

variable {j : ℕ} {s : ℝ} {S : X →L[ℝ] X}
    {N : ℝ → X → X} {W : Submodule ℝ X}
variable {B₀ : X →L[ℝ] X} {M₀ : ℝ → X → X}

/-- Successively remove the coefficients of degrees one, three and
five. Each is invisible before any comparison of individual bonds. -/
theorem three_coefficients
    (cf : Cubic F P A T N) (cg : Cubic G H S B₀ M₀)
    (r : Split F U A T) (af : AnalyticOnNhd ℝ F univ)
    (hg : Complete G) (ag : AnalyticOnNhd ℝ G univ)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, SameJet (r.complete.atTime |t|) (hg.atTime |t|))
    (x : X) (Z : ℝ → X) (hz : Continuous Z)
    (hc : ∀ s : ℝ, N s x - M₀ s x = N 0 x - M₀ 0 x - (s^2) • Z s) :
    P x - H x ∈ quiet A T L ∧ N 0 x - M₀ 0 x ∈ quiet A T L ∧ Z 0 ∈ quiet A T L := by
  let W := quiet A T L
  let D (s : ℝ) := N s x - M₀ s x
  have hd : Continuous D := (cf.regular.comp (continuous_id'.prodMk continuous_const)).sub
    (cg.regular.comp (continuous_id'.prodMk continuous_const))
  have ex (s : ℝ) :
      F (s • x) - G (s • x) = s • (P x - H x) - (s^3) • D s := by
    rw [cf.expands,cg.expands,sub_sub_sub_comm,smul_sub,smul_sub]
  have h₁ : P x - H x ∈ W := by
    let D₁ (s : ℝ) := P x - H x - (s^2) • D s
    have h₁ : Continuous D₁ := continuous_const.sub ((continuous_id'.pow _).smul hd)
    have a := cf.test_jet r af hg ag cg.still hl hn hj (x := x)
      (m := 1) (by decide) h₁ (fun s => by
        rw [ex,pow_one,show D₁ s = P x-H x-(s^2) • D s from rfl,smul_sub _ (P x-H x) _,smul_smul,
          show s*s^2 = s^3 by ring,sub_self]
        exact Submodule.zero_mem _)
    simpa [D₁] using a
  have h₃ : D 0 ∈ W := by
    have a := cf.test_jet r af hg ag cg.still hl hn hj (x := x)
      (m := 3) (by decide) hd.neg (fun s => by
        rw [ex,smul_neg,sub_neg_eq_add,sub_add_cancel]
        exact Submodule.smul_mem _ _ h₁)
    simpa using a
  refine ⟨h₁,h₃,cf.test_jet r af hg ag cg.still hl hn hj (x := x)
    (m := 5) (by decide) hz ?_⟩
  intro s
  have eq : D s = D 0 - (s^2) • Z s := hc s
  rw [ex,eq,smul_sub _ (D 0) _,smul_smul,show s^3*s^2 = s^5 by ring,sub_sub_eq_add_sub]
  have heq : s • (P x-H x) + (s^5) • Z s - (s^3) • D 0 - (s^5) • Z s =
      s • (P x-H x) - (s^3) • D 0 := by abel
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₃)

assert_kernel_only three_coefficients

end TetraStereo.Engine.RingSaddle.Passage
end
