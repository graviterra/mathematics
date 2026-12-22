import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPositionCoefficient

/-!
# Three invisible coefficients from the restricted endpoint jet
-/
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology ContDiff
open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {h t : ℝ} {hc : Complete F} {hg : Complete G}
  {x y p d : X} {z : X × X} {n : ℕ}
  {A T P H K S : X →L[ℝ] X} {M N : ℝ → X → X}
  {Q R : X × X → X}

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {J : ι → X →L[ℝ] Y}
    {e f' : ι → Bond X Y} {I I' : Finset ι} {i : ι}
    {B : X →L[ℝ] X} {Z : ℝ → X → X}

/-- Two forms recover three successive force coefficients modulo the
invisible space. Only the reference force needs to be odd. -/
theorem position_coefficients
    (cf : Cubic F P A T N) (cg : Cubic G H S B M)
    (r : Split F U A T) (af : AnalyticOnNhd ℝ F univ)
    (hg : Complete G) (ag : AnalyticOnNhd ℝ G univ) (hG : Work G V)
    (ho : ∀ x, F (-x) = -F x) (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, SamePositions (posMap r.complete |t|) (posMap hg |t|))
    (hn₁ : ContDiff ℝ 1 (Function.uncurry N)) (hm₁ : ContDiff ℝ 1 (Function.uncurry M))
    (hz : ContDiff ℝ 1 (Function.uncurry Z))
    (hc : ∀ s x, N s x - M s x = N 0 x - M 0 x - s^2 • Z s x)
    (x : X) :
    P x - H x ∈ quiet A T L ∧ N 0 x - M 0 x ∈ quiet A T L ∧ Z 0 x ∈ quiet A T L := by
  let W := quiet A T L
  let D := fun s x => N s x - M s x
  have hd : ContDiff ℝ 1 (Function.uncurry D) := hn₁.sub hm₁
  have ex (s : ℝ) (x : X) :
      F (s • x) - G (s • x) = s • (P x - H x) - s^3 • D s x := by
    rw [cf.expands,cg.expands,sub_sub_sub_comm,smul_sub,smul_sub]
  have test := fun {m : ℕ} {R : ℝ → X → X} =>
    cf.position_coefficient r af hg ag hG cg.still ho hl hn hj (m := m) (D := R)
  have h₁ (y : X) : P y - H y ∈ W := by
    let R := fun (s : ℝ) (x : X) => P x - H x - s^2 • D s x
    have hR : ContDiff ℝ 1 (Function.uncurry R) :=
      ((P.contDiff.comp contDiff_snd).sub (H.contDiff.comp contDiff_snd)).sub
        ((contDiff_fst.pow 2).smul hd)
    have a := test (m := 0) (by decide) hR (fun s x => by
      rw [ex,show (0:ℕ)+1 = 1 by rfl,pow_one,show R s x = P x - H x - s^2 • D s x from rfl,
        smul_sub _ (P x-H x) _,smul_smul,show s*s^2 = s^3 by ring,sub_self]
      exact W.zero_mem) y
    simpa [R] using a
  have h₃ (y : X) : D 0 y ∈ W := by
    have hD : ContDiff ℝ 1 (Function.uncurry (fun s x => -D s x)) := hd.neg
    have a := test (m := 2) (by decide) hD (fun s x => by
      rw [ex,show (2:ℕ)+1 = 3 by rfl,smul_neg,sub_neg_eq_add,sub_add_cancel]
      exact W.smul_mem _ (h₁ x)) y
    simpa using a
  refine ⟨h₁ x,h₃ x,test (m := 4) (by decide) hz ?_ x⟩
  intro s y
  have eq : D s y = D 0 y - s^2 • Z s y := hc s y
  rw [ex,eq,smul_sub _ (D 0 y) _,smul_smul,
    show s^3*s^2 = s^5 by ring,show (4:ℕ)+1 = 5 by rfl]
  have heq : s • (P y-H y) - (s^3 • D 0 y - s^5 • Z s y) - s^5 • Z s y =
      s • (P y-H y) - s^3 • D 0 y := by abel
  rw [heq]
  exact W.sub_mem (W.smul_mem _ (h₁ y)) (W.smul_mem _ (h₃ y))

assert_kernel_only position_coefficients

end TetraStereo.Engine.RingSaddle.Passage
end
