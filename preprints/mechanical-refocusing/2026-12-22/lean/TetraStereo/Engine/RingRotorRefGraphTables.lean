import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphTwin

/-! # Factored stiffness arrays and their action on vector contrasts -/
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

def table (r : ℝ) (f : α → ℝ) (g : β → ℝ) (e : α × β) := r * f e.1 * g e.2

variable (hc : ∀ i, 0 < c i) (hd : ∀ j, 0 < d j)

theorem first_table (x : Pos (α ⊕ β) Y) (i : α) :
    K hc hd Y (table r f g) x (inl i) =
      (-(r*(∑ j, g j)*f i*c i^2)) • x (inl i) +
      (c i*f i) • r • ∑ j, (d j*g j) • x (inr j) := by
  rw [first]
  simp only [table,edge_apply,net,Sum.elim_inl,Sum.elim_inr,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_neg_distrib,Finset.sum_smul,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by module

theorem second_table (x : Pos (α ⊕ β) Y) (j : β) :
    K hc hd Y (table r f g) x (inr j) =
      (-(r*(∑ i, f i)*g j*d j^2)) • x (inr j) +
      (d j*g j) • r • ∑ i, (c i*f i) • x (inl i) := by
  rw [second]
  simp only [table,edge_apply,net,Sum.elim_inl,Sum.elim_inr,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_neg_distrib,Finset.sum_smul,Finset.smul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by module

omit [DecidableEq α] [FiniteDimensional ℝ Y] in
theorem cancel (h : ∀ i, f i*c i^2*σ i = σ i) (hz : ∑ i, σ i = 0) (y : Y) :
    ∑ i, (c i*f i) • (c i*σ i) • y = 0 := by
  have a (i) : c i*f i*(c i*σ i) = σ i := by
    calc
      _ = f i * c i^2 * σ i := by ring
      _ = _ := h i
  simp only [smul_smul,a,← Finset.sum_smul,hz,zero_smul]

omit [DecidableEq α] [DecidableEq β] in
theorem baseline (hf : ∑ i, f i = M) (hg : ∑ j, g j = M) (hw : r*M = w^2)
    (hl : ∀ i, f i*c i^2*σ i = σ i) (hr : ∀ j, g j*d j^2*τ j = τ j)
    (hs : ∑ i, σ i = 0) (ht : ∑ j, τ j = 0) (y : Y) :
    K hc hd Y (table r f g) (L c σ y) = -(w^2) • L c σ y ∧
    K hc hd Y (table r f g) (R d τ y) = -(w^2) • R d τ y := by
  classical
  constructor
  · ext z; rcases z with i|j
    · rw [first_table,hg,hw]
      simp only [L,PiLp.smul_apply,WithLp.ofLp_toLp,Sum.elim_inr,Sum.elim_inl,smul_zero,
        Finset.sum_const_zero,add_zero,smul_smul]
      congr 1
      linear_combination -w^2*c i * hl i
    · rw [second_table]
      simp [L,cancel hl hs]
  · ext z; rcases z with i|j
    · rw [first_table]
      simp [R,cancel hr ht]
    · rw [second_table,hf,hw]
      simp only [R,PiLp.smul_apply,WithLp.ofLp_toLp,Sum.elim_inr,Sum.elim_inl,smul_zero,
        Finset.sum_const_zero,add_zero,smul_smul]
      congr 1
      linear_combination -w^2*d j * hr j

theorem change_of_table (hs : ∑ i, σ i = 0) (ht : ∑ j, τ j = 0)
    (k : α × β → ℝ) (x : Pos (α ⊕ β) Y) :
    K hc hd Y (k + table δ σ τ) x - K hc hd Y k x =
      L c σ (δ • ∑ j, (d j*τ j) • x (inr j)) +
      R d τ (δ • ∑ i, (c i*σ i) • x (inl i)) := by
  have eq : K hc hd Y (k + table δ σ τ) = K hc hd Y k + K hc hd Y (table δ σ τ) := by
    simp only [K,linearBonds,Pi.add_apply,neg_add,add_smul,Finset.sum_add_distrib]
  rw [eq,ContinuousLinearMap.add_apply,add_sub_cancel_left]
  ext z; rcases z with i|j
  · rw [first_table,ht]
    simp [L,R]
  · rw [second_table,hs]
    simp [L,R]

assert_kernel_only table
assert_kernel_only first_table
assert_kernel_only second_table
assert_kernel_only cancel
assert_kernel_only baseline
assert_kernel_only change_of_table
end Twin
end TetraStereo.Engine.RingSaddle.Passage
end
