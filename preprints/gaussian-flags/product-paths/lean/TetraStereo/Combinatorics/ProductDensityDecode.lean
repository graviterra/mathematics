import TetraStereo.Combinatorics.ProductDensity

/-! # Simultaneous agreement of the lifted product partitions

Given the product rule on the original alphabet, all lifted levels agree
on one common set of density tending to one. The order of quantifiers
matches the comparison hypothesis of `TreeExtend.dense_same`.
-/
namespace Graviterra.LossGrid
open Fintype Radix Filter Topology
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {P : ∀ i, ℝ → Setoid (A i)} {R : ℝ → Setoid (∀ i, A i)}
    (c : Clock) (B : ∀ i, Code (P i)) (C : Code R)

theorem product_decode
    (joint : ∀ t x y, (R t).r x y ↔ ∀ i, (P i t).r (x i) (y i)) :
    ∃ K : ∀ k, Finset (c.Bits (∀ i, A i) k),
      Tendsto (fun k => ((K k).card : ℝ) / card (c.Bits (∀ i, A i) k)) atTop (𝓝 1) ∧
      ∀ k t z, z ∈ K k → ∀ w, w ∈ K k →
        ((C.lift c k t).r z w ↔ ∀ i, ((B i).lift c k t).r
          (((c.product A).link k).symm z i) (((c.product A).link k).symm w i)) := by
  obtain ⟨K,dense,decode⟩ := product_dense c B C
  refine ⟨K,dense,?_⟩
  intro k t z hz w hw
  obtain ⟨x,rfl,sx,gx,_,fx⟩ := decode k z hz
  obtain ⟨y,rfl,sy,gy,_,fy⟩ := decode k w hw
  rw [C.decode c k t gx gy sx sy]
  simp only [joint]
  rw [forall_comm]
  apply forall_congr'
  intro i
  rw [(fx i).2.2,(fy i).2.2,(B i).decode c k t
    (fx i).2.1 (fy i).2.1 (fx i).1 (fy i).1]
  rfl

#print axioms product_decode
end
end Graviterra.LossGrid
