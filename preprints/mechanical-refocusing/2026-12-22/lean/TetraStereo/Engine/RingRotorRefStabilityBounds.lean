import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilitySystem

/-! # Uniform control of lower nonlinear terms from actual lower moments -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

open Transport

variable {R B m ε : ℝ} {Q : Type} [Fintype Q] {q : Q → Row P} {d : ℕ}

def BiasBound (P : X →L[ℝ] X) (J : ι → X →L[ℝ] Y) (q : Q → Row P)
    (R B h : ℝ) (n : ℕ) (K : ℝ) : Prop :=
  ∀ a b : System P J R, a.Bounded B → b.Bounded B → ∀ j < n,
  ∀ D, 0 ≤ D → (∀ k < j, ∀ i, |gap (a.atoms i) (b.atoms i) k| ≤ D) →
    ∀ t, |a.error b (q t) h j| ≤ K*D

theorem bounds (q : Q → Row P) (J : ι → X →L[ℝ] Y) (hR : 0 ≤ R)
    (hB : 0 ≤ B) (h : ℝ) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ BiasBound P J q R B h n K := by
  choose K hn hb using fun (j : Fin n) (t : Q) => (q t).bounded J h j.val (B*(1+R)^j.val)
  obtain ⟨L,hL⟩ := (finite_range (fun p : Fin n × Q => K p.1 p.2)).bddAbove
  refine ⟨max 0 L,le_max_left _ _,?_⟩
  intro a b ha hb' j hj D hD lo t
  let m : Fin n := ⟨j,hj⟩
  refine (hb m t _ _ (b.box_bound hR hB hb' j) (a.box_bound hR hB ha j)).trans ?_
  exact mul_le_mul ((hL (mem_range_self (m,t))).trans (le_max_right _ _))
    (a.diff_bound b hD lo) (norm_nonneg _) (le_max_left _ _)

assert_kernel_only bounds
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
