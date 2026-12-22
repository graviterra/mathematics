import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateFormula
import TetraStereo.Engine.RingRotorRefMixedRateRank

/-! # Actual mixed readings supply every hypothesis of the triangular transport theorem -/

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
variable {R B m ε : ℝ} {p : ℕ}
open Transport

theorem bounded (P : X →L[ℝ] X) (J : ι → X →L[ℝ] Y) (v : κ → X)
    (S C : κ → ℝ → ℝ) (h : ℝ) (j : ℕ) (q : Test κ) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p r, ‖p‖ ≤ B → ‖r‖ ≤ B →
      |bias P J v S C h j q p - bias P J v S C h j q r| ≤ K*‖p-r‖ :=
  lip_mixed (aux_smooth P J j) (Stability.complete P J j)
    h (v q.1) (v q.2.1) (v q.2.2) (impulse v S C h q.2.2) _ _ B

def Observed (a b : Stability.System P J R) (v : κ → X) (S C : κ → ℝ → ℝ)
    (h : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ j < n, ∀ q, |report b v S C h j q - report a v S C h j q| ≤ ε

variable [Fintype κ]

theorem response (ax : Axes J P v w d y) (wave : Waves w S C)
    (ht : 0 < h) (hR : 0 ≤ R) (hB : 0 ≤ B) (n : ℕ) :
    ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧
      ∀ a b : Stability.System P J R, a.Bounded B → b.Bounded B → ∀ ε,
        Observed a b v S C h n ε → Nonempty (Response a.atoms b.atoms n L K ε (Test κ)) := by
  obtain ⟨Z,L,hl,inv,cb⟩ := inverse ax.rank wave ht n
  choose K hn hb using fun (j : Fin n) (q : Test κ) =>
    bounded P J v S C h j.val q (B*(1+R)^j.val)
  obtain ⟨M,hM⟩ := (finite_range (fun p : Fin n × Test κ => K p.1 p.2)).bddAbove
  refine ⟨L,max 0 M,hl,le_max_left _ _,?_⟩
  intro a b ha hb' ε obs
  refine ⟨⟨matrix d S C h,Z,residual a b v S C h,?_,?_,inv,cb⟩⟩
  · intro j hj t
    rw [← point ax wave a b ht j]
    exact obs j hj t
  · intro j hj D hD lo t
    let m : Fin n := ⟨j,hj⟩
    refine (hb m t _ _ (b.box_bound hR hB hb' j) (a.box_bound hR hB ha j)).trans ?_
    exact mul_le_mul ((hM (mem_range_self (m,t))).trans (le_max_right _ _))
      (a.diff_bound b hD lo) (norm_nonneg _) (le_max_left _ _)

assert_kernel_only bounded
assert_kernel_only response
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
