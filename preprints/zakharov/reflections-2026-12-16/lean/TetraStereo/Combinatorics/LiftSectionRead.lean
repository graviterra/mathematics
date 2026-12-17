import Mathlib.LinearAlgebra.Dual.Lemmas
import TetraStereo.KernelOnly

/-! # Local dependence gives a dual reading respecting every support

To construct the reading of an old vertex, quotient by all *other* old
vertices. The dimension increases by only one compared to quotienting by
all old vertices. Thus it suffices to test relations with one more mark
than the codimension, even if there are infinitely many marks.
-/
namespace Zakharov.Lattice
open Finset Submodule Module
open scoped Classical
variable {K V ι κ : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι] {X : ι → V} {Z : κ → V} {F : κ → Finset ι} {d : ℕ}

/-- A local condition on representations of at most d+1 marked columns.
Repeated marks, and an empty family, are permitted. -/
def LocalRead (K : Type) [Field K] [Module K V] (d : ℕ)
    (X : ι → V) (Z : κ → V) (F : κ → Finset ι) : Prop :=
  ∀ (i : ι) (α : Type) [Fintype α], Fintype.card α ≤ d+1 →
    ∀ a : α → κ, (∀ j, i ∉ F (a j)) →
    ∀ (w : ι → K) (c : α → K), (∑ j, w j • X j) = ∑ j, c j • Z (a j) → w i = 0

variable [FiniteDimensional K V]

theorem LocalRead.dual (h : LocalRead K d X Z F) (ind : LinearIndependent K X)
    (dim : finrank K V ≤ Fintype.card ι + d) (i : ι) :
    ∃ f : Module.Dual K V, f (X i) = 1 ∧ (∀ j, j ≠ i → f (X j) = 0) ∧
      (∀ q, i ∉ F q → f (Z q) = 0) := by
  let A := univ.erase i
  let W := span K (Set.range (fun j : ↥A => X j.val))
  have size : finrank K (V ⧸ W) ≤ d+1 := by
    have rwk : finrank K W = Fintype.card ι - 1 := by
      have ii : LinearIndependent K (fun j : ↥A => X j.val) :=
        ind.comp _ Subtype.val_injective
      rw [finrank_span_eq_card ii,Fintype.card_coe]
      exact card_erase_of_mem (mem_univ i) |>.trans (by rw [card_univ])
    have hi := W.finrank_quotient_add_finrank
    omega
  let v (q : {q // i ∉ F q}) := W.mkQ (Z q.val)
  let U := span K (Set.range v)
  have miss : W.mkQ (X i) ∉ U := by
    intro hm
    obtain ⟨α,a,_,hs,hi⟩ := exists_linearIndependent' K v
    letI : Finite α := hi.finite
    letI := Fintype.ofFinite α
    have card := hi.fintype_card_le_finrank.trans size
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun K).mp (hs.symm ▸ hm :
      W.mkQ (X i) ∈ span K (Set.range (v ∘ a)))
    let s := ∑ j, c j • Z (a j).val
    have sub : s - X i ∈ W := by
      rw [← W.ker_mkQ, LinearMap.mem_ker,map_sub,sub_eq_zero]
      simp only [s,map_sum,map_smul]
      exact hc
    obtain ⟨u,hu⟩ := (mem_span_range_iff_exists_fun K).mp sub
    let w (j : ι) := if hj : j ∈ A then u ⟨j,hj⟩ else 1
    have sum : ∑ j, w j • X j = s := by
      have off : ∑ j ∈ A, w j • X j = s - X i := by
        rw [← sum_attach A (fun j => w j • X j)]
        exact (sum_congr rfl fun j _ => by rw [show w j.val = u j from dif_pos j.property]).trans hu
      rw [← add_sum_erase _ _ (mem_univ i),off]
      simp [w,A]
    have wi := h i α card (fun j => (a j).val) (fun j => (a j).property) w c sum
    simp [w,A] at wi
  rw [←Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at miss
  push_neg at miss
  obtain ⟨g,hg,ng⟩ := miss
  refine ⟨(g (W.mkQ (X i)))⁻¹ • g.comp W.mkQ,inv_mul_cancel₀ ng,?_,?_⟩
  · intro j ne
    have mem : X j ∈ W := subset_span ⟨⟨j,mem_erase.mpr ⟨ne,mem_univ j⟩⟩,rfl⟩
    have van : W.mkQ (X j) = 0 := LinearMap.mem_ker.mp (W.ker_mkQ.symm ▸ mem)
    simp [van]
  · intro q miss
    have mem : W.mkQ (Z q) ∈ U := subset_span ⟨⟨q,miss⟩,rfl⟩
    exact mul_eq_zero_of_right _ ((Submodule.mem_dualAnnihilator g).mp hg _ mem)

assert_kernel_only LocalRead.dual
end Zakharov.Lattice
