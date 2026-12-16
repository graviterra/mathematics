import TetraStereo.Combinatorics.ShortExactLayerNines
import TetraStereo.Combinatorics.ShortExactPlaneSize

/-!
# A balanced binary split rules out the triangular obstruction

The midpoint bound forces eighteen labels on the split side, with
both other sides of size twenty-one. In the auxiliary prime field,
each nonconstant binary level holds at most nine labels, forcing
equality on both levels.
-/
namespace Zakharov.Transport.Trio
open Finset Last Specialize.Triple EmptySimplexPacking
variable {m p q : ℕ} {K : Type} [Field K] {B : Configuration (Fin m) 2} {k : Fin 3}

private theorem mid_binary (small : SmallSide B k)
    {R : Fin m → ℤ} (bit : ∀ i ∈ side B k, R i = 0 ∨ R i = 1)
    (cap : ∀ a t : ℤ, ((side B k).filter (fun i => R i = a ∧ along B k i = t)).card ≤ 4) :
    (block B k 1).card ≤ 8 ∧ (∃ i ∈ side B k, R i = 0) ∧ ∃ i ∈ side B k, R i = 1 := by
  let F (a : ℤ) := (side B k).filter (fun i => R i = a ∧ along B k i = 1)
  have sub : block B k 1 ⊆ F 0 ∪ F 1 := by
    intro i hi
    obtain ⟨hs,ht⟩ := mem_filter.mp hi
    exact mem_union.mpr ((bit i hs).imp (fun h => mem_filter.mpr ⟨hs,h,ht⟩)
      (fun h => mem_filter.mpr ⟨hs,h,ht⟩))
  have le := (card_le_card sub).trans (card_union_le _ _)
  have many := small.2.2.1
  have cz : (F 0).card ≤ 4 := cap 0 1
  have co : (F 1).card ≤ 4 := cap 1 1
  have hit (a) (h : 0 < (F a).card) : ∃ i ∈ side B k, R i = a := by
    obtain ⟨i,hi⟩ := card_pos.mp h
    exact ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩
  exact ⟨by omega,hit 0 (by omega),hit 1 (by omega)⟩

variable [Fact p.Prime] [Fact q.Prime] [Algebra (ZMod p) K]
    {X : Fin m → E K} {Y : Fin m → E (ZMod q)}

theorem binary_bound [Finite K] (hp : 2^1048576 < p) (hq : 2^1048576 < q) (hi : m ≤ 126)
    (ht : Family.Plane.Triangle (fun i => B i 0) (fun i => B i 1))
    (hx : Readout p (point (reduce p B) X)) (hy : Hollow q (point (reduce q B) Y))
    (tr : RowsTransfer (point (reduce p B) X) (point (reduce q B) Y)) (small : SmallSide B k)
    (R : Fin m → ℤ) (bit : ∀ i ∈ side B k, R i = 0 ∨ R i = 1)
    (aff : Short.affine (point (reduce p B) X ∘ (Subtype.val : ↥(side B k) → Fin m))
      (R ∘ Subtype.val))
    (cap : ∀ a t : ℤ, ((side B k).filter (fun i => R i = a ∧ along B k i = t)).card ≤ 4) :
    m ≤ weak p 5 := by
  obtain ⟨mid,⟨i,hi',h₀⟩,⟨j,hj,h₁⟩⟩ := mid_binary small bit cap
  obtain ⟨_,_,_,size,other⟩ := small.2.2.2.2 mid
  let S := side B k
  let e : Fin S.card ↪ Fin m := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he (i) : e i ∈ side B k := (S.equivFin.symm i).property
  have onto (j) (hj : j ∈ side B k) : ∃ i, e i = j :=
    ⟨S.equivFin ⟨j,hj⟩,by simp [e]⟩
  obtain ⟨u,rfl⟩ := onto i hi'
  obtain ⟨v,rfl⟩ := onto j hj
  obtain ⟨Z,hz,h⟩ := cut e he hy
  have af : Short.affine Z (R ∘ e) := by
    obtain ⟨c,l,hl⟩ := aff
    refine h.affine (f:=id) (tr _ e _ (fun w => ?_) ⟨c,l,fun w => hl ⟨e w,he w⟩⟩)
    rcases bit _ (he w) with r|r <;> simp only [Function.comp_apply,r] <;> decide +kernel
  let F (a : ℤ) := S.filter fun i => R i = a
  have lim (a) : (F a).card ≤ 9 := by
    let T := univ.filter (fun i => R (e i) = a)
    have sub : F a ⊆ T.image e := by
      intro l hl
      obtain ⟨hs,ha⟩ := mem_filter.mp hl
      obtain ⟨w,rfl⟩ := onto l hs
      exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
    have ne : ((R ∘ e) u : ZMod q) ≠ ((R ∘ e) v : ZMod q) := by simp [h₀,h₁]
    rw [← Last.three hq]
    exact (card_le_card sub).trans (card_image_le.trans
      (level_prime (d:=3) hz af ne T a (fun i hi => (mem_filter.mp hi).2)))
  have nine (a : ℤ) (ha : a = 0 ∨ a = 1) : (F a).card = 9 := by
    have sub : S ⊆ F 0 ∪ F 1 := fun i hi => mem_union.mpr
      ((bit i hi).imp (fun r => mem_filter.mpr ⟨hi,r⟩) (fun r => mem_filter.mpr ⟨hi,r⟩))
    have tot : 18 ≤ (F 0).card + (F 1).card :=
      size.ge.trans ((card_le_card sub).trans (card_union_le _ _))
    have l₀ := lim 0
    have l₁ := lim 1
    clear hp hq
    rcases ha with rfl|rfl <;> omega
  have big : 3 * 2 ^ m < p :=
    (Nat.mul_le_mul_left 3 (Last.power hi)).trans_lt
      ((by decide +kernel : 3 * (2:ℕ)^126 ≤ 2^128).trans_lt
        ((Last.power (by decide : 128 ≤ 1048576)).trans_lt hp))
  exact split_triangle big ht hx k (split_of_nines hp hq hi ht hx hy tr R bit nine aff cap)
    (fun j ne => full_side hp hq hi hx hy tr (other j ne).ge)

assert_kernel_only binary_bound
#print axioms Zakharov.Transport.Trio.binary_bound
end Zakharov.Transport.Trio
