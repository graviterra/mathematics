import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRigidityAlternate
import TetraStereo.Engine.RingRotorRefSharpCancel

/-! # Optimality on every certified frame with positive weights -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Physical

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

open Endpoint Refocus Transport Modal

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {h : ℝ} {r n : ℕ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {u : ι → σ → ℝ} {w : ι → ℝ}
    {D : (σ → ℝ) →ₗ[ℝ] X} {y : ι → Y}

variable {a : ι} {d : ℕ}

theorem Pair.matrix (p : Pair J w a d) :
    near p.I p.e 0 = linearBonds J w ∧ near p.K p.f 0 = linearBonds J w := by
  rw [physical_linear p.left,physical_linear p.right,p.wl,p.wr]
  exact ⟨rfl,rfl⟩

omit [FiniteDimensional ℝ X] in
theorem zero_symm : (0 : X →L[ℝ] X).toLinearMap.IsSymmetric := by
  intro x y
  simp

abbrev launch (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) :=
  (splitField I e 0 zero_symm).complete

theorem Pair.hidden (p : Pair J w a d) (hh : 0 ≤ h) (j : ℕ) (hj : j ≤ 2*d+4) :
    iteratedFDeriv ℝ j ((launch p.I p.e).atTime h) 0 =
    iteratedFDeriv ℝ j ((launch p.K p.f).atTime h) 0 := by
  have af : AnalyticOnNhd ℝ (field p.I p.e 0) univ := mixed_analytic _ _ _
  have ag : AnalyticOnNhd ℝ (field p.K p.f 0) univ := mixed_analytic _ _ _
  have o := Multi.isBigO p.left p.right (p.matrix.1.trans p.matrix.2.symm) (d+1) p.low
  have t := (launch p.I p.e).atTime_sub_isBigO (launch p.K p.f) af.contDiff ag.contDiff
    zero_mixed zero_mixed o hh
  exact analytic_jet_eq_of_isBigO ((launch p.I p.e).analytic_atTime af h)
    ((launch p.K p.f).analytic_atTime ag h) t j (by omega)

theorem Pair.detect (p : Pair J w a d) (fr : Frame J u D y)
    (rank : PairRank (profiles n u w)) (hl : h ∈ L) (hn : h ≠ 0) :
    ¬ Measured L (2*d+4) p.I p.e p.K p.f 0 0 zero_symm zero_symm := by
  have ax := fr.axes p.left (k := 0) (n := n) (by rw [p.wl]; exact rank)
  rw [show linearBonds J 0 = 0 by simp [linearBonds]] at ax
  obtain ⟨v,μ,z,b⟩ := ax
  intro e
  rw [show 2*d+4 = 2*(d+2) by omega] at e
  apply p.different
  refine (b.certify p.left p.right zero_symm zero_symm hl hn (by omega) e (.inl ?_)).2
  intro i
  obtain ⟨c1,c2⟩ := p.cap i
  exact (Finset.card_union_le _ _).trans (by omega)

theorem Pair.separates (p : Pair J w a d) (fr : Frame J u D y)
    (rank : PairRank (profiles n u w)) (hl : h ∈ L) (hn : h ≠ 0) :
    observation (field p.I p.e 0) L ≠ observation (field p.K p.f 0) L :=
  fun e => p.detect fr rank hl hn (measured zero_symm zero_symm e _)

assert_kernel_only Pair.matrix
assert_kernel_only zero_symm
assert_kernel_only launch
assert_kernel_only Pair.hidden
assert_kernel_only Pair.detect
assert_kernel_only Pair.separates

end TetraStereo.Engine.RingSaddle.Passage.Multi.Physical
end
