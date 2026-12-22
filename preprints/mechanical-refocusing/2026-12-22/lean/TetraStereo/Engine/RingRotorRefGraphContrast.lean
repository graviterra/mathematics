import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphTables

/-! # Frequency splitting and invisibility on arbitrary contrasts -/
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

def size (c σ : α → ℝ) := ∑ i, (c i * σ i)^2

omit [DecidableEq α] in
theorem size_pos (hc : ∀ i, 0 < c i) (hn : ∃ i, σ i ≠ 0) : 0 < size c σ := by
  obtain ⟨i,hi⟩ := hn
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero
    (mul_ne_zero (hc i).ne' hi)⟩

omit [DecidableEq α] [FiniteDimensional ℝ Y] in
theorem self (c σ : α → ℝ) (y : Y) :
    ∑ i, (c i*σ i) • (c i*σ i) • y = size c σ • y := by
  simp only [size,smul_smul,sq,Finset.sum_smul]

variable (hc : ∀ i, 0 < c i) (hd : ∀ j, 0 < d j)

theorem cross (hs : ∑ i, σ i = 0) (ht : ∑ j, τ j = 0) (k : α × β → ℝ) (y : Y) :
    let P := K hc hd Y (k + table δ σ τ)
    let A := K hc hd Y k
    P (L c σ y) - A (L c σ y) = (δ * size c σ) • R d τ y ∧
    P (R d τ y) - A (R d τ y) = (δ * size d τ) • L c σ y := by
  intro P A
  unfold P A
  rw [change_of_table hc hd hs ht,change_of_table hc hd hs ht]
  constructor <;> ext z <;> rcases z with i|j <;> simp [L,R,self] <;> module

omit [DecidableEq α] [DecidableEq β] [FiniteDimensional ℝ Y] [Fintype α] [Fintype β] in
theorem nonzero [Nontrivial Y] (hd : ∀ j, 0 < d j) (hn : ∃ j, τ j ≠ 0) :
    ∃ y : Y, (R d τ y : Pos (α ⊕ β) Y) ≠ 0 := by
  obtain ⟨j,hj⟩ := hn
  obtain ⟨y,hy⟩ := exists_ne (0:Y)
  refine ⟨y,fun e => ?_⟩
  exact smul_ne_zero (mul_ne_zero (hd j).ne' hj) hy
    (congrArg (fun x : Pos (α ⊕ β) Y => x (inr j)) e)

omit [DecidableEq α] [DecidableEq β] in
theorem hidden {p : α × β → Stretch}
    (hi : ∀ i j, 0 < (p (i,j)).rest → σ i = 0 ∧ τ j = 0)
    (k : α × β → ℝ) (hk : ∀ i, 0 < k i) (y : Y) :
    let T := Stretch.test ((net hc hd).edge Y) (fun i => adjust (p i) (k i) (hk i))
    T (L c σ y) = 0 ∧ T (R d τ y) = 0 := by
  intro T
  unfold T
  rw [Stretch.test_iff,Stretch.test_iff]
  constructor <;> rintro ⟨i,j⟩ h
  · rw [left hc hd,(hi i j ((pattern _ _ _).mp h)).1,mul_zero,zero_smul]
  · rw [right hc hd,(hi i j ((pattern _ _ _).mp h)).2,mul_zero,zero_smul,neg_zero]

assert_kernel_only size
assert_kernel_only size_pos
assert_kernel_only self
assert_kernel_only cross
assert_kernel_only nonzero
assert_kernel_only hidden
end Twin
end TetraStereo.Engine.RingSaddle.Passage
end
