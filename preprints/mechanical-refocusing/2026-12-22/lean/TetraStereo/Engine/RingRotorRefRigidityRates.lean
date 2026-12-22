import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRigiditySharp
import TetraStereo.Engine.RingRotorRefMixedRateGraph

/-! # Both graph stability exponents with a common constant -/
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

open Stability MixedRate
variable {κ : Type} [Fintype κ] {v : κ → X} {μ : κ → ℝ} {z : κ → ι → ℝ}
    {S C : κ → ℝ → ℝ} {R B m : ℝ}

/-- A single constant covers all measured edges, the two-cap estimate
and the one-sided estimate. Both use the same launch directions. -/
def Rates (P : X →L[ℝ] X) (J : ι → X →L[ℝ] Y) (v : κ → X) (S C : κ → ℝ → ℝ)
    (r : ℕ) (h R B m : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ a b : System P J R, a.Bounded B → b.Bounded B → ∀ ε, 0 ≤ ε →
    Observed a b v S C h (2*r) ε → ∀ i, ∀ ha : 0 < (a.atoms i).mass,
    ∀ hb : 0 < (b.atoms i).mass, m ≤ (b.atoms i).mass →
    ((a.nodes i).card ≤ r → (b.nodes i).card ≤ r →
      W ((a.atoms i).unit ha) ((b.atoms i).unit hb) (2*r-1) ≤
        A * ε^(1/((2*r-1:ℕ):ℝ))) ∧
    ((∀ j, (a.nodes j).card ≤ r) →
      (∀ t, |report b v S C h (2*r) (t,t,t) - report a v S C h (2*r) (t,t,t)| ≤ ε) →
      W ((a.atoms i).unit ha) ((b.atoms i).unit hb) (2*r) ≤
        A * ε^(1/((2*r:ℕ):ℝ)))

theorem rates (ax : Axes J P v μ z y) (wave : Waves μ S C)
    (hr : 1 ≤ r) (ht : 0 < h) (hR : 0 ≤ R) (hB : 0 ≤ B) (hm : 0 < m) :
    Rates P J v S C r h R B m := by
  obtain ⟨k,hk,l⟩ := MixedRate.E7_two ax wave hr ht hR hB hm
  choose f pos bound using MixedRate.E7_one ax wave hr ht hR hB hm
  have eq : 0 ≤ ∑ i, f i := Finset.sum_nonneg fun i _ => (pos i).le
  refine ⟨k+∑ i, f i,by positivity,?_⟩
  intro a b ab bb ε hp obs i ha hb low
  constructor
  · intro x y
    exact (l a b ab bb ε hp obs i ha hb low x y).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right eq) (by positivity))
  intro x diag
  have le : f i ≤ ∑ j, f j := Finset.single_le_sum (f := f)
    (fun j _ => (pos j).le) (Finset.mem_univ i)
  exact (bound i a b ab bb ε hp obs diag ha hb low x).trans
    (mul_le_mul_of_nonneg_right (le.trans (le_add_of_nonneg_left hk.le)) (by positivity))

/-- The real symmetric stiffness matrix supplies all the modal data. -/
theorem frame_rates (fr : Frame J u D y) (rank : PairRank (profiles n u w)) :
    ∃ (v : Fin (Fintype.card σ) → X) (μ : Fin (Fintype.card σ) → ℝ)
        (d : Fin (Fintype.card σ) → ι → ℝ) (S C : Fin (Fintype.card σ) → ℝ → ℝ),
      Axes J (linearBonds J w) v μ d y ∧ Waves μ S C ∧
      ∀ (r : ℕ) (h R B m : ℝ), 1 ≤ r → 0 < h → 0 ≤ R → 0 ≤ B → 0 < m →
        Rates (linearBonds J w) J v S C r h R B m := by
  obtain ⟨b,freq,s⟩ := Modes.exists u w
  let μ := fun i => -freq i
  obtain ⟨S,C,wave⟩ := Waves.exists μ
  have ax : Axes J (linearBonds J w) (fun i => D (b i)) μ (coordinates u b) y := by
    refine ⟨?_,fr.unit,fun i j => fr.action j (b i),s.fourth rank⟩
    intro i
    have p := congrArg D (s.eigen i)
    rw [stiffness_apply,map_sum,map_smul] at p
    unfold μ
    rw [linearBonds,ContinuousLinearMap.sum_apply,neg_smul,← p,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,fr.action,map_smul,
      fr.load,map_smul,smul_smul,neg_mul,neg_smul]
  exact ⟨_,_,_,S,C,ax,wave,fun _ _ _ _ _ => rates ax wave⟩

assert_kernel_only Rates
assert_kernel_only rates
assert_kernel_only frame_rates

end TetraStereo.Engine.RingSaddle.Passage.Multi.Physical
end
