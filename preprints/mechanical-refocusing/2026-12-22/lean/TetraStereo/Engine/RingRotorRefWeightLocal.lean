import Mathlib.Topology.Algebra.MvPolynomial
import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWeightChart

/-! # Positive, full-rank realizations with prescribed nearby power sums -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Matrix
open scoped Topology

variable {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
    {n k : ℕ} {u : ι → σ → ℝ} {w : ι → ℝ} {a : Fin n → ι}

variable [DecidableEq ι]

def traceData (n : ℕ) (u : ι → σ → ℝ) (w : ι → ℝ) (p : Fin n) :=
  powerSum (stiffness u w) p.val

theorem traceChart_insert (x : Fin n → ℝ) :
    traceChart u a w x = traceData n u (w + insertWeights a x) := by
  have eq : stiffness u (w + insertWeights a x) = stiffness u w + stiffness (u ∘ a) x :=
    (map_add (weightOp u) w (insertWeights a x)).trans
      (congrArg (stiffness u w + ·) (stiffness_insert u a x))
  unfold traceData
  rw [eq]
  rfl

theorem positive_witness (ha : LinearIndependent ℝ (u ∘ a))
    (hp : certificate k u ≠ 0) :
    ∃ w, (∀ i, 0 < w i) ∧ (selected u a w).det ≠ 0 ∧
      MvPolynomial.eval w (certificate k u) ≠ 0 := by
  have op : IsOpen (⋂ i, {x : ι → ℝ | 0 < x i}) :=
    isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  obtain ⟨v,hv,he⟩ := (generic_poly (mul_ne_zero (minor_nonzero ha) hp)).inter_open_nonempty _ op
    ⟨fun _ => 1,mem_iInter.mpr fun _ => (show (0:ℝ) < 1 by exact zero_lt_one)⟩
  refine ⟨v,mem_iInter.mp hv,?_⟩
  simpa only [mem_setOf_eq,map_mul,mul_ne_zero_iff,minor_eval] using he

/-- The trace chart realizes an open neighborhood with positive weights
and the modal test satisfied throughout. -/
theorem realizable (ha : LinearIndependent ℝ (u ∘ a)) (hp : certificate k u ≠ 0) :
    ∃ w, (∀ i, 0 < w i) ∧ ∀ᶠ y in 𝓝 (traceData n u w),
      ∃ v, (∀ i, 0 < v i) ∧ PairRank (profiles k u v) ∧ traceData n u v = y := by
  obtain ⟨w,hw,hm,hp⟩ := positive_witness ha hp
  refine ⟨w,hw,?_⟩
  have eq : traceChart u a w 0 = traceData n u w := by
    funext p
    simp only [traceChart,map_zero,add_zero,traceData]
  rw [← eq,← traceChart_open hm,eventually_map]
  have c : Continuous (fun x => w + insertWeights a x) := by
    apply continuous_const.add
    apply continuous_pi
    intro e
    exact continuous_finset_sum _ (fun i _ => by
      by_cases h : e = a i
      · simp only [if_pos h]; exact continuous_apply i
      · simp only [if_neg h]; exact continuous_const)
  have t : Tendsto (fun x => w + insertWeights a x) (𝓝 0) (𝓝 w) := by
    simpa only [show insertWeights a 0 = 0 from by ext; simp [insertWeights],add_zero]
      using (c.tendsto 0)
  have h₁ : ∀ᶠ v in 𝓝 w, ∀ i, 0 < v i := eventually_all.mpr fun i =>
    (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hw i))
  have h₂ := (MvPolynomial.continuous_eval (certificate k u)).continuousAt.eventually
    (eventually_ne_nhds hp)
  filter_upwards [t.eventually h₁,t.eventually h₂] with x hx he
  exact ⟨_,hx,(certified _ _ _).mp he,(traceChart_insert x).symm⟩

assert_kernel_only traceChart_insert
assert_kernel_only positive_witness
assert_kernel_only realizable
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
