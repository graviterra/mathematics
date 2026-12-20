import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-! # A single invariant domain, even when the cube is too small

An arbitrary partial code need not support a group action. Remove all
translates of its bad words. One domain then serves every relabeling, at
a cost bounded by the size of the group times the original shortfall.
-/
namespace Graviterra.Radix
open Fintype Equiv
open scoped Classical
noncomputable section
variable {G W B : Type} [Group G] [Fintype G] [Fintype W] [Fintype B]

structure Core (ρ : G →* Perm W) (B : Type) where
  words : Finset W
  stable : ∀ g : G, ∀ w ∈ words, ρ g w ∈ words
  put : ↥words ↪ B

theorem trim (ρ : G →* Perm W) (S : Finset W) :
    ∃ T : Finset W, T ⊆ S ∧ (∀ g : G, ∀ w ∈ T, ρ g w ∈ T) ∧
      card W - T.card ≤ card G * (card W - S.card) := by
  let U := Finset.univ \ S
  let bad := Finset.univ.biUnion fun g : G => U.map (ρ g).toEmbedding
  have bad_iff (w : W) : w ∈ bad ↔ ∃ g : G, ∃ v ∈ U, ρ g v = w := by
    simp only [bad,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_map,Equiv.coe_toEmbedding]
  refine ⟨Finset.univ \ bad, ?_, ?_, ?_⟩
  · intro w hw
    by_contra e
    exact (Finset.mem_sdiff.mp hw).2 ((bad_iff w).mpr
      ⟨1,w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,e⟩,by simp⟩)
  · intro g w hw
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun e => (Finset.mem_sdiff.mp hw).2 ?_⟩
    obtain ⟨a,v,hv,r⟩ := (bad_iff _).mp e
    exact (bad_iff w).mpr ⟨g⁻¹*a,v,hv,by rw [map_mul,Perm.mul_apply,r];simp⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
      Nat.sub_sub_self (Finset.card_le_univ bad)]
    have h : bad.card ≤ ∑ g : G, (U.map (ρ g).toEmbedding).card :=
      Finset.card_biUnion_le
    simpa [U,Finset.card_sdiff_of_subset (Finset.subset_univ S)] using h

theorem core_exists (ρ : G →* Perm W) (B : Type) [Fintype B] :
    ∃ a : Core ρ B, card W - a.words.card ≤ card G * (card W - card B) := by
  obtain ⟨S,_,e⟩ := Finset.exists_subset_card_eq
    (show min (card W) (card B) ≤ (Finset.univ : Finset W).card by
      rw [Finset.card_univ]; exact min_le_left _ _)
  obtain ⟨T,t,h,b⟩ := trim ρ S
  have p := Finset.card_le_card t
  have le : card ↥T ≤ card B := by rw [Fintype.card_coe]; omega
  refine ⟨⟨T,h,(Function.Embedding.nonempty_of_card_le le).some⟩,?_⟩
  exact b.trans (Nat.mul_le_mul_left _ (by omega))

namespace Core
omit [Fintype G] [Fintype W] [Fintype B]
variable {ρ : G →* Perm W} (a : Core ρ B)

def shift : G →* Perm ↥a.words where
  toFun g := {
    toFun := fun w => ⟨ρ g w.val,a.stable g _ w.property⟩
    invFun := fun w => ⟨ρ g⁻¹ w.val,a.stable g⁻¹ _ w.property⟩
    left_inv := fun w => Subtype.ext (by simp)
    right_inv := fun w => Subtype.ext (by simp) }
  map_one' := by ext w; simp
  map_mul' g h := by ext w; simp

def act : G →* Perm B := (Perm.viaEmbeddingHom a.put).comp a.shift

theorem on_word (g : G) (w : ↥a.words) :
    a.act g (a.put w) = a.put ⟨ρ g w.val,a.stable g _ w.property⟩ :=
  Perm.viaEmbedding_apply (a.shift g) a.put w

theorem outside (g : G) (b : B) (e : b ∉ Set.range a.put) : a.act g b = b :=
  Perm.viaEmbedding_apply_of_notMem (a.shift g) a.put b e

end Core
#print axioms trim
#print axioms core_exists
#print axioms Core.act
#print axioms Core.on_word
#print axioms Core.outside
end
end Graviterra.Radix
