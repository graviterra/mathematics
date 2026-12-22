import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityThreshold

/-! # E4 with the optimal degree read directly from the signed weights -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

def signDegree (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y)
    (K : ι → Finset ℝ) (f : ι → ℝ → Bond X Y) :=
  Finset.univ.sup fun i => Signs.threshold (I i ∪ K i)
    (fun x => mass K f i x - mass I e i x)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem degree_iff (n : ℕ) :
    SignedBy I e K f n ↔ signDegree I e K f ≤ n := by
  simp only [SignedBy,signDegree,Finset.sup_le_iff,Finset.mem_univ,true_implies]
  exact forall_congr' fun i => Signs.exact_degree _ _ _

theorem E4_counted [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) :
    observation (field I e H) L = observation (field K f P) L ↔
      ∀ t ∈ L, SamePositionsOrder (2*signDegree I e K f)
        (posMap (splitField I e H hh).complete |t|) (posMap (splitField K f P hp).complete |t|) :=
  positions_signed p he hf hh hp hl hn ((degree_iff _).mpr le_rfl)

assert_kernel_only degree_iff
assert_kernel_only E4_counted
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
