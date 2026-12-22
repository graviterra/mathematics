import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorIslandFlow
import TetraStereo.Engine.RingRotorVolumeGerm

/-!
# Bounded potential sublevels give both a finite invariant volume and a phase bound
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

open Metric
open scoped NNReal
variable {D J : Set X} {B C E : ℝ} [FiniteDimensional ℝ X]

/-- No assumption on the growth rate at infinity. -/
def Confining (U : X → ℝ) := ∀ E : ℝ, ∃ R : ℝ, ∀ x : X, U x < E → ‖x‖ ≤ R

theorem Confining.box (h : Confining U) (hc : Continuous U) (E : ℝ) :
    ∃ R : ℝ, shell U E ⊆ closedBall 0 R := by
  obtain ⟨R,hr⟩ := h E
  obtain ⟨M,hm⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max R (E + M + 1),?_⟩
  rintro ⟨x,v⟩ (hx : kinetic v + U x < E)
  have hx' : ‖x‖ ≤ R := hr x ((le_add_of_nonneg_left (show 0 ≤ kinetic v by
    unfold kinetic; positivity)).trans_lt hx)
  have hi : -U x ≤ M := (neg_le_abs _).trans (hm x (by simpa using hx'))
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  refine max_le_max hx' ?_
  unfold kinetic at hx
  change ‖v‖ ≤ _
  nlinarith only [hx,hi,sq_nonneg (‖v‖-1)]

theorem Confining.confined [MeasurableSpace X] [BorelSpace X]
    (h : Confining U) (hc : Continuous U) : Confined U := by
  intro E
  obtain ⟨R,hr⟩ := h.box hc E
  exact ((measure_mono hr).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne

assert_kernel_only Confining.box
assert_kernel_only Confining.confined

end TetraStereo.Engine.RingSaddle.Passage
end
