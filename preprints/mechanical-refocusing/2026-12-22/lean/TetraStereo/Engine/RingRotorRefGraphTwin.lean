import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphShift

/-! # All complete bipartite graphs, with independent site masses -/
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

def net (hc : ∀ i, 0 < c i) (hd : ∀ j, 0 < d j) : Network (α ⊕ β) (α × β) where
  l e := inl e.1
  r e := inr e.2
  apart _ := by simp
  simple := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp
  c := Sum.elim c d
  pos := by rintro (i|j); exact hc i; exact hd j

variable (hc : ∀ i, 0 < c i) (hd : ∀ j, 0 < d j)

abbrev K (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    (k : α × β → ℝ) := linearBonds (X := Pos (α ⊕ β) Y) (Y := Y) ((net hc hd).edge Y) k

def L (c σ : α → ℝ) (y : Y) : Pos (α ⊕ β) Y :=
  WithLp.toLp 2 (Sum.elim (fun i => (c i * σ i) • y) (fun _ => 0))

def R (d τ : β → ℝ) (y : Y) : Pos (α ⊕ β) Y :=
  WithLp.toLp 2 (Sum.elim (fun _ => 0) (fun j => (d j * τ j) • y))

omit [DecidableEq α] [DecidableEq β] [FiniteDimensional ℝ Y] in
theorem left (y : Y) (i : α) (j : β) :
    (net hc hd).edge Y (i,j) (L c σ y) = (c i ^ 2 * σ i) • y := by
  rw [edge_apply]
  change c i • (c i * σ i) • y - d j • (0:Y) = _
  rw [smul_zero,sub_zero,smul_smul,sq,mul_assoc]

omit [DecidableEq α] [DecidableEq β] [FiniteDimensional ℝ Y] in
theorem right (y : Y) (i : α) (j : β) :
    (net hc hd).edge Y (i,j) (R d τ y) = -((d j ^ 2 * τ j) • y) := by
  rw [edge_apply]
  change c i • (0:Y) - d j • (d j * τ j) • y = _
  rw [smul_zero,zero_sub,smul_smul,sq,mul_assoc]

theorem first (k : α × β → ℝ) (x : Pos (α ⊕ β) Y) (i : α) :
    K hc hd Y k x (inl i) =
    ∑ j, (-(k (i,j) * c i)) • ((net hc hd).edge Y (i,j) x) := by
  have coord (v : α × β → Pos (α ⊕ β) Y) :
      (∑ e, v e) (inl i) = ∑ e, v e (inl i) :=
    map_sum (PiLp.proj 2 (fun _ : α ⊕ β => Y) (inl i) : Pos (α ⊕ β) Y →L[ℝ] Y) v _
  rw [K,linearBonds_apply,assembled,coord,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Network.entry,show (net hc hd).s (inl i) (i,j) = 1 from (net hc hd).left (i,j)]
    change (1*c i) • _ = _
    rw [one_mul,smul_smul,mul_neg,mul_comm]
  intro j _ hj
  apply Finset.sum_eq_zero
  intro l _
  rw [Network.entry]
  simp [Network.s,net,Ne.symm hj]

theorem second (k : α × β → ℝ) (x : Pos (α ⊕ β) Y) (j : β) :
    K hc hd Y k x (inr j) =
    ∑ i, (k (i,j) * d j) • ((net hc hd).edge Y (i,j) x) := by
  have coord (v : α × β → Pos (α ⊕ β) Y) :
      (∑ e, v e) (inr j) = ∑ e, v e (inr j) :=
    map_sum (PiLp.proj 2 (fun _ : α ⊕ β => Y) (inr j) : Pos (α ⊕ β) Y →L[ℝ] Y) v _
  rw [K,linearBonds_apply,assembled,coord,Fintype.sum_prod_type,Finset.sum_comm]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Network.entry,show (net hc hd).s (inr j) (i,j) = -1 from (net hc hd).right (i,j)]
    change (-1*d j) • _ = _
    rw [neg_one_mul,smul_smul,neg_mul_neg,mul_comm]
  intro l _ hl
  apply Finset.sum_eq_zero
  intro i _
  rw [Network.entry]
  simp [Network.s,net,Ne.symm hl]

assert_kernel_only net
assert_kernel_only left
assert_kernel_only right
assert_kernel_only first
assert_kernel_only second
end Twin
end TetraStereo.Engine.RingSaddle.Passage
end
