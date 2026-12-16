import TetraStereo.Combinatorics.ShortTransportChartPivot

/-!
# Counting the free entries of a normalized chart

If the residual rank is r, a three-row chart needs only r(n−3−r)
free entries. Three chosen labels serve as affine anchors. Another
r labels carry an identity matrix, and the unused rows vanish.
-/
namespace Zakharov.Transport
open Finset

private theorem degrees {r n : ℕ} (h : 9 ≤ n) (hr : r ≤ 3) :
    r * (n - (3 + r)) ≤ 3 * (n - 6) := by
  interval_cases r <;> omega

theorem count_free {K I : Type} [Field K] [Fintype I] [DecidableEq I]
    {n : ℕ} (h : 9 ≤ n) (b : Fin 3 → Fin n) (hb : Function.Injective b)
    (a : I → Fin 3) (ha : Function.Injective a) (c : I → Fin n) (hc : Function.Injective c)
    (U : I → Fin n → K) (unit : ∀ i j, U i (c j) = if i = j then 1 else 0)
    (zero : ∀ i j, U i (b j) = 0) :
    ∃ u : Fin (3*(n-6)) → K, ∀ i j,
      Function.extend a U 0 j i = 0 ∨ Function.extend a U 0 j i = 1 ∨
        ∃ k, Function.extend a U 0 j i = u k := by
  classical
  have dis : Disjoint (univ.image b) (univ.image c) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    obtain ⟨l,_,hl⟩ := mem_image.mp hj
    have hz := zero l k
    rw [← hl,unit,if_pos rfl] at hz
    exact one_ne_zero hz
  let S := univ \ (univ.image b ∪ univ.image c)
  have hcard : Fintype.card (I × ↥S) ≤ 3 * (n - 6) := by
    rw [Fintype.card_prod,Fintype.card_coe]
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),card_union_of_disjoint dis,
      card_image_of_injective _ hb,card_image_of_injective _ hc,card_univ,card_univ,card_univ,
      Fintype.card_fin,Fintype.card_fin]
    exact degrees h (by simpa using Fintype.card_le_of_injective a ha)
  let e := (Fintype.equivFin (I × ↥S)).toEmbedding.trans (Fin.castLEEmb hcard)
  let v : I × ↥S → K := fun x => U x.1 x.2.val
  refine ⟨Function.extend e v 0,fun i j => ?_⟩
  by_cases hj : ∃ t, a t = j
  · obtain ⟨t,rfl⟩ := hj
    rw [ha.extend_apply]
    by_cases hi : i ∈ univ.image b ∪ univ.image c
    · rcases mem_union.mp hi with h|h
      · obtain ⟨l,_,rfl⟩ := mem_image.mp h
        exact .inl (zero t l)
      · obtain ⟨l,_,rfl⟩ := mem_image.mp h
        rw [unit]
        split
        · exact .inr (.inl rfl)
        · exact .inl rfl
    · let z : I × ↥S := (t,⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩)
      exact .inr (.inr ⟨e z,(e.injective.extend_apply v 0 z).symm⟩)
  · left
    rw [Function.extend_apply' (f := a) U (0 : Fin 3 → Fin n → K) j hj]
    rfl

assert_kernel_only count_free
end Zakharov.Transport
