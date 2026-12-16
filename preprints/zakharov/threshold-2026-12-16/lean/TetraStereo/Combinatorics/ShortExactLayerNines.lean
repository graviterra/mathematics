import TetraStereo.Combinatorics.ShortExactLayerDirection
import TetraStereo.Combinatorics.ShortExactLayerLarge
import TetraStereo.Combinatorics.ShortExactLayer

/-!
# A binary side with two nine-label layers

The cap of four per point forces both layers to meet the first
endpoint. Hence the binary row has a nonzero transverse coefficient.
Each layer supplies another direction. The other two sides supply
full frames as soon as their populations reach twenty-one.
-/
namespace Zakharov.Transport.Trio
open Finset Last Specialize.Triple EmptySimplexPacking
variable {m p q : ℕ} {K : Type} [Field K] {B : Configuration (Fin m) 2} {k : Fin 3}

private theorem at_zero
    (ht : Family.Plane.Triangle (fun i => B i 0) (fun i => B i 1)) {R : Fin m → ℤ}
    (cap : ∀ a t : ℤ, ((side B k).filter (fun i => R i = a ∧ along B k i = t)).card ≤ 4)
    {a : ℤ} (nine : ((side B k).filter (fun i => R i = a)).card = 9) :
    ∃ i ∈ side B k, R i = a ∧ along B k i = 0 := by
  by_contra! bad
  let F (t : ℤ) := (side B k).filter (fun i => R i = a ∧ along B k i = t)
  have sub : (side B k).filter (fun i => R i = a) ⊆ F 1 ∪ F 2 := by
    intro i hi
    obtain ⟨hs,hr⟩ := mem_filter.mp hi
    have ne := bad i hs hr
    have lev : along B k i = 1 ∨ along B k i = 2 := by
      have := ht.1 i
      dsimp only at this
      unfold along at *
      split at * <;> omega
    exact mem_union.mpr (lev.imp (fun e => mem_filter.mpr ⟨hs,hr,e⟩)
      (fun e => mem_filter.mpr ⟨hs,hr,e⟩))
  have lim := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (cap a 1) (cap a 2)))
  omega

variable [Fact p.Prime] [Fact q.Prime] [Algebra (ZMod p) K]
    {X : Fin m → E K} {Y : Fin m → E (ZMod q)}

theorem split_of_nines (hp : 2^1048576 < p) (hq : 2^1048576 < q) (hi : m ≤ 126)
    (ht : Family.Plane.Triangle (fun i => B i 0) (fun i => B i 1))
    (hx : Readout p (point (reduce p B) X)) (hy : Hollow q (point (reduce q B) Y))
    (tr : RowsTransfer (point (reduce p B) X) (point (reduce q B) Y))
    (R : Fin m → ℤ) (bit : ∀ i ∈ side B k, R i = 0 ∨ R i = 1)
    (nine : ∀ a : ℤ, a = 0 ∨ a = 1 → ((side B k).filter (fun i => R i = a)).card = 9)
    (aff : Short.affine (point (reduce p B) X ∘ (Subtype.val : ↥(side B k) → Fin m))
      (R ∘ Subtype.val))
    (cap : ∀ a t : ℤ, ((side B k).filter (fun i => R i = a ∧ along B k i = t)).card ≤ 4) :
    Split (reduce p B) X (side B k) := by
  let S := side B k
  let e : Fin S.card ↪ Fin m := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he (i) : e i ∈ side B k := (S.equivFin.symm i).property
  have onto (j) (hj : j ∈ side B k) : ∃ i, e i = j :=
    ⟨S.equivFin ⟨j,hj⟩,by simp [e]⟩
  obtain ⟨u,hu,h₀,t₀⟩ := at_zero ht cap (nine 0 (.inl rfl))
  obtain ⟨w,hw,h₁,t₁⟩ := at_zero ht cap (nine 1 (.inr rfl))
  obtain ⟨i,rfl⟩ := onto _ hu
  obtain ⟨j,rfl⟩ := onto _ hw
  obtain ⟨c,l,hl⟩ := aff
  let d (r : Fin 3) := l (Fin.natAdd 2 r)
  let v (r : Fin 2) := l (Fin.castAdd 3 r)
  have val (u) (hu : u ∈ side B k) : (R u : K) =
      c + (∑ r, v r * (B u r : K)) + test d (X u) := by
    have h := hl ⟨u,hu⟩
    rw [Fin.sum_univ_add (a:=2) (b:=3)] at h
    simpa [point,reduce,v,d,test,add_assoc] using h
  obtain ⟨s,b,hb⟩ := along_affine e he v
  have eq (u) : (R (e u) : K) =
      c + s + b * (along B k (e u) : K) + test d (X (e u)) := by
    rw [val _ (he u),hb,← add_assoc c]
  have nd : d ≠ 0 := by
    intro hd
    have ez : (0:K) = c + s := by simpa [h₀,t₀,hd,test] using eq i
    have eo : (1:K) = c + s := by simpa [h₁,t₁,hd,test] using eq j
    exact zero_ne_one (ez.trans eo.symm)
  have trR : Short.affine (point (reduce q B) Y ∘ e) (R ∘ e) := by
    refine tr _ e _ (fun u => ?_) ⟨c,l,fun u => hl ⟨e u,he u⟩⟩
    rcases bit _ (he u) with h|h <;> simp only [Function.comp_apply,h] <;> decide +kernel
  refine ⟨d,fun u => (R u : ZMod p),c,v,?_,?_,?_⟩
  · intro u hu
    rcases bit _ hu with h|h <;> simp [h]
  · intro u hu
    simpa [reduce] using val u hu
  · intro z hz
    obtain ⟨a,ha,rfl⟩ : ∃ a : ℤ, (a = 0 ∨ a = 1) ∧ z = (a : ZMod p) := by
      rcases hz with rfl|rfl
      · exact ⟨0,.inl rfl,by simp⟩
      · exact ⟨1,.inr rfl,by simp⟩
    have filt : (side B k).filter (fun i => (R i : ZMod p) = (a : ZMod p)) =
        (side B k).filter (fun i => R i = a) := by
      apply filter_congr
      intro u hu
      rcases bit _ hu with h|h <;> rcases ha with rfl|rfl <;> simp [h]
    rw [filt]
    exact layer_on hp hq hi hx hy tr e he onto trR h₀ h₁ nd eq a (nine a ha).ge

assert_kernel_only split_of_nines
#print axioms Zakharov.Transport.Trio.split_of_nines
end Zakharov.Transport.Trio
