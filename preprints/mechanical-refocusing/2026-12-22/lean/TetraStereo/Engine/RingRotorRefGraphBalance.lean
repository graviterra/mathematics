import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphContrast

/-! # Balancing the two sides by rank-one positive weights -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Set Refocus Generic MeasureTheory
open scoped Topology InnerProductSpace


namespace Twin
open Network ExchangeLaw Sum Tuning
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {c f σ : α → ℝ} {d g τ : β → ℝ} {M a b w u v h r δ Δ : ℝ}

/-- Place any excess at one vertex outside the chosen contrast. -/
theorem fill (hc : ∀ i, 0 < c i) (hz : ∃ i, σ i = 0)
    (hm : ∑ i, (c i ^ 2)⁻¹ < M) :
    ∃ f : α → ℝ, (∀ i, 0 < f i) ∧ (∑ i, f i = M) ∧ ∀ i, f i*c i^2*σ i = σ i := by
  obtain ⟨j,hj⟩ := hz
  let e := M - ∑ i, (c i ^ 2)⁻¹
  have he : 0 < e := sub_pos.mpr hm
  refine ⟨fun i => (c i ^ 2)⁻¹ + if i = j then e else 0,?_,?_,?_⟩
  · intro i
    exact add_pos_of_pos_of_nonneg (inv_pos.mpr (pow_pos (hc i) 2)) (by split <;> positivity)
  · simp [Finset.sum_add_distrib,e]
  · intro i
    by_cases h : i = j
    · simp [h,hj]
    simp [h,inv_mul_cancel₀ (pow_ne_zero 2 (hc i).ne')]

omit [DecidableEq α] [DecidableEq β] in
theorem tune (hh : 0 < h) (ha : 0 < a) (hb : 0 < b) (hm : 0 < M)
    (hf : ∀ i, 0 < f i) (hg : ∀ j, 0 < g j) (σ : α → ℝ) (τ : β → ℝ) :
    ∃ w u v Δ δ r : ℝ, Negative h w ∧ Negative h u ∧ Negative h v ∧
      u^2 = w^2-Δ ∧ v^2 = w^2+Δ ∧ δ*(a*b) = Δ ∧ 0 < δ ∧ r*M = w^2 ∧
      (∀ e, 0 < table r f g e) ∧ ∀ e, 0 < (table r f g + table δ σ τ) e := by
  let A := fun e : α × β => f e.1*g e.2/M
  let B := fun e : α × β => σ e.1*τ e.2/(a*b)
  obtain ⟨n,hn⟩ := threshold A B fun e => div_pos (mul_pos (hf e.1) (hg e.2)) hm
  let s := Real.pi/h
  let w := s * (index n^2+1)
  let Δ := 4*s^2*index n*(index n^2-1)
  obtain ⟨hw,hu,hv,e,f',t,p⟩ := triple hh n
  have hw' : 0 < w^2 := pow_pos hw.1 _
  have hΔ : 0 < Δ := t
  refine ⟨w,_,_,Δ,Δ/(a*b),w^2/M,hw,hu,hv,e,f',div_mul_cancel₀ _ (by positivity),
    div_pos hΔ (by positivity),div_mul_cancel₀ _ hm.ne',fun i =>
      mul_pos (mul_pos (div_pos hw' hm) (hf _)) (hg _),?_⟩
  intro i
  have e₁ : table (w^2/M) f g i = w^2*A i := by unfold table A; ring
  have e₂ : table (Δ/(a*b)) σ τ i = Δ*B i := by unfold table B; ring
  rw [Pi.add_apply,e₁,e₂]
  linarith only [hn n le_rfl w Δ t p i,mul_le_mul_of_nonneg_left (neg_le_abs (B i)) hΔ.le]

assert_kernel_only fill
assert_kernel_only tune
end Twin
end TetraStereo.Engine.RingSaddle.Passage
end
