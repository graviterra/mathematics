import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRelease
import TetraStereo.Engine.RingRotorRefModalGraph
import TetraStereo.Engine.RingRotorRefModalSpectrum

/-! # From the actual spring constants to the algebraic rank test -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {κ : Type} {d : Fin n → ι → ℝ} {z x : Fin n → ι → ℝ} {μ : Fin n → ℝ}
    {c : ι → ℝ}
open Matrix
variable {R S : Type} [CommRing R] [CommRing S]
    {σ : Type} [Fintype σ] [DecidableEq σ] {u : ι → σ → ℝ} {w : ι → ℝ}
    {b : Fin n → σ → ℝ}
variable {D : (σ → ℝ) →ₗ[ℝ] X} {y : ι → Y} {k : ι → ℝ}

/-- A single spatial axis in the physical system. The two relations are
the action of the edge and the corresponding adjoint load on this axis. -/
structure Frame (J : ι → X →L[ℝ] Y) (u : ι → σ → ℝ) (D : (σ → ℝ) →ₗ[ℝ] X)
    (y : ι → Y) : Prop where
  unit : ∀ i, ‖y i‖ = 1
  action : ∀ i x, J i (D x) = (u i ⬝ᵥ x) • y i
  load : ∀ i, (J i).adjoint (y i) = D (u i)

def effective (k : ι → ℝ) (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (i : ι) : ℝ :=
  k i + ∑ t ∈ I i, ((e i t).k - (e i t).k*(e i t).rest/(e i t).a)

omit [DecidableEq σ] in
theorem stiffness_apply (u : ι → σ → ℝ) (w : ι → ℝ) (x : σ → ℝ) :
    stiffness u w *ᵥ x = ∑ i, (w i * (u i ⬝ᵥ x)) • u i := by
  funext j
  simp only [mulVec,stiffness,of_apply,dotProduct,Finset.sum_mul,Finset.mul_sum,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  ring

omit [DecidableEq σ] in
theorem Frame.force (fr : Frame J u D y) (he : Valid J I e) (k : ι → ℝ) (x : σ → ℝ) :
    near I e (linearBonds J k) (D x) = -D (stiffness u (effective k I e) *ᵥ x) := by
  rw [near,nearMatrix,linearBonds,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.sum_apply,Finset.sum_sigma,← Finset.sum_add_distrib,
    stiffness_apply,map_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,fr.action,map_smul,fr.load]
  simp only [effective,add_mul,Finset.sum_mul,add_smul,Finset.sum_smul,map_add,map_sum,map_smul,
    neg_add,← Finset.sum_neg_distrib,neg_mul,neg_smul,smul_smul]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [Bond.near,Bond.linear,(he i a ha).1,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,fr.action,map_smul,
    fr.load,smul_smul]
  module

theorem Frame.axes (fr : Frame J u D y) (he : Valid J I e)
    (rank : PairRank (profiles n u (effective k I e))) :
    ∃ (v : Fin (Fintype.card σ) → X) (μ : Fin (Fintype.card σ) → ℝ)
      (d : Fin (Fintype.card σ) → ι → ℝ), Axes J (near I e (linearBonds J k)) v μ d y := by
  obtain ⟨b,μ,s⟩ := Modes.exists u (effective k I e)
  refine ⟨fun i => D (b i),fun i => -μ i,coordinates u b,?_,fr.unit,?_,s.fourth rank⟩
  · intro i
    rw [fr.force he,s.eigen,map_smul,neg_smul]
  · exact fun i j => fr.action j (b i)

assert_kernel_only stiffness_apply
assert_kernel_only Frame.force
assert_kernel_only Frame.axes
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
