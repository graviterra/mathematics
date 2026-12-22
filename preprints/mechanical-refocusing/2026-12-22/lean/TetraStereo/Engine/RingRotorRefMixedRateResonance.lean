import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateGraph
import TetraStereo.Engine.RingRotorRefMixedRateTaylor
import TetraStereo.Engine.RingRotorRefWeightReturn

/-! # At a prescribed complete return one velocity slot suffices -/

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

variable {σ : Type} [Fintype σ] {u : ι → σ → ℝ} {g : ι → ℝ}
    {D : (σ → ℝ) →ₗ[ℝ] X} {R B m ε : ℝ}
open Transport Matrix

/-- Launches supported on internal modes require no translation measurements. -/
def launch (D : (σ → ℝ) →ₗ[ℝ] X) (ρ : Resonance u g h)
    (i : {i // i ≠ ρ.z}) := D ⇑(ρ.b i)

theorem resonant_axes (fr : Frame J u D y) (ρ : Resonance u g h) :
    Axes J (linearBonds J g) (launch D ρ)
      (fun i => -(angular h (ρ.m i))^2) (fun i e => u e ⬝ᵥ ⇑(ρ.b i)) y := by
  refine ⟨?_,fr.unit,fun i e => fr.action e _,ρ.fourth⟩
  intro i
  have he := congrArg D (ρ.eigen i)
  rw [stiffness_apply,map_sum,map_smul] at he
  unfold launch
  rw [linearBonds,ContinuousLinearMap.sum_apply,neg_smul,← he,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,fr.action,map_smul,fr.load,
    map_smul,smul_smul,neg_mul,neg_smul]

theorem resonant_waves (fr : Frame J u D y) (ρ : Resonance u g h) (ht : 0 < h) :
    ∃ (S C : {i // i ≠ ρ.z} → ℝ → ℝ) (w : {i // i ≠ ρ.z} → ℝ)
      (d : {i // i ≠ ρ.z} → ι → ℝ),
      Axes J (linearBonds J g) (launch D ρ) w d y ∧ Waves w S C ∧
      ∀ i, S i h = 0 ∧ C i h = 1 := by
  let w := fun i : {i // i ≠ ρ.z} => -(angular h (ρ.m i))^2
  obtain ⟨S,C,wc⟩ := Waves.exists w
  refine ⟨S,C,w,_,resonant_axes fr ρ,wc,?_⟩
  intro i
  have hh : ρ.m i ≠ 0 := fun e => i.property (ρ.simple (e.trans ρ.translation.symm))
  obtain ⟨s,c⟩ := oscillator_return (m:=ρ.m i) ht (wc.flow i) (fun hz => (hh hz).elim)
  exact ⟨s.trans (wc.start i),c.trans (wc.velocity i)⟩

assert_kernel_only resonant_axes
assert_kernel_only resonant_waves
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
