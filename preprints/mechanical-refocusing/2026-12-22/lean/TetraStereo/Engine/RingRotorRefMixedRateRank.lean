import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateKernel

/-! # Two launch modes suffice at every order under fourth rank -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate

open Set Filter Asymptotics Endpoint Refocus Modal Stability
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {κ : Type} {v : κ → X} {w : κ → ℝ} {d : κ → ι → ℝ}
    {y : ι → Y} {S C : κ → ℝ → ℝ} {F G : X → X} {j l : ℕ}

theorem live (rank : FourthRank d) (i : ι) : ∃ a, d a i ≠ 0 := by
  classical
  by_contra! h
  have p := rank (Pi.single i 1) (by
    intro a b
    simp [Pi.single_apply,h]) i
  simp at p

theorem injective (rank : FourthRank d) (wave : Waves w S C) (ht : 0 < h)
    (j : ℕ) (u : ι → ℝ)
    (zero : ∀ q, ∑ i, matrix d S C h j q i * u i = 0) : u = 0 := by
  have kill (a : κ) (i : ι) : u i * (d a i)^(2*j) = 0 := by
    apply rank (fun i => u i * (d a i)^(2*j))
    intro c b
    apply (mul_eq_zero.mp _).resolve_left (factor_ne wave ht j a c b)
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (zero (a,c,b))
    simp only [matrix]
    ring
  funext i
  obtain ⟨a,ha⟩ := live rank i
  exact (mul_eq_zero.mp (kill a i)).resolve_right (pow_ne_zero _ ha)

theorem inverse [Fintype κ] (rank : FourthRank d) (wave : Waves w S C)
    (ht : 0 < h) (n : ℕ) :
    ∃ (B : ℕ → ι → Test κ → ℝ) (L : ℝ), 0 ≤ L ∧
      (∀ j < n, ∀ u : ι → ℝ, ∀ i, ∑ t, B j i t * (∑ e, matrix d S C h j t e * u e) = u i) ∧
      (∀ j < n, ∀ i, ∑ t, |B j i t| ≤ L) := by
  choose B hb using fun j => inverse_exists (matrix d S C h j) (injective rank wave ht j)
  obtain ⟨L,hL⟩ := (finite_range (fun p : Fin n × ι => ∑ t, |B p.1.val p.2 t|)).bddAbove
  exact ⟨B,max 0 L,le_max_left _ _,fun j _ => hb j,fun j hj i =>
    le_trans (hL (mem_range_self ((⟨j,hj⟩ : Fin n),i))) (le_max_right _ _)⟩

assert_kernel_only live
assert_kernel_only injective
assert_kernel_only inverse
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
