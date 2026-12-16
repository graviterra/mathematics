import TetraStereo.Combinatorics.LeapSelectionLift
import TetraStereo.Combinatorics.LeapColor
import TetraStereo.Combinatorics.LeapHJ

/-! # Assembly of the proper-subfamily obstruction -/

namespace EmptySimplex.Leap.Selection

open Finset EmptySimplex.Contraction
open scoped Classical

open EmptySimplexPacking

/-- A packaged statement with ordinary vector-space coordinates. -/
def Obstruction (p s C : ℕ) [Fact p.Prime] : Prop :=
  ∃ (r : ℕ) (X : Type) (_ : Fintype X) (S : X → Set (Space p r)),
    (∀ x, (S x).Nonempty) ∧
    (∀ x z, ∀ y ∈ S x, y ∈ S z → x = z) ∧
    ProperHollow S ∧
    (∀ x : Fin p → X, count S x % (p^s) = if Same x then 1 else 0) ∧
    Misses S C

/-- Every existential in the proper-subfamily obstruction is realized. The
precision, odd prime and number of hollow covering sets are arbitrary. -/
theorem obstruction (p s C : ℕ) [Fact p.Prime] (hp : 2 < p) (hs : 0 < s) (hC : 0 < C) :
    Obstruction p s C := by
  let M := p^s
  have hm : 1 < M := one_lt_pow₀ (by omega : 1 < p) hs.ne'
  letI : NeZero M := ⟨by omega⟩
  obtain ⟨k,hk⟩ := color_bound p (C * ((p-1) * ((p-1) * (p * M)) + 1)) hp
  let K := Fin C × Role p k M
  letI : Nonempty K := ⟨⟨⟨0,hC⟩,none⟩⟩
  obtain ⟨X,η,hX,hη,u,π,hu,hπ,hr,hf,hg⟩ := lift_exists p k hp K
  let e := (Fintype.equivFin (η ⊕ Coordinate p k M)).symm
  refine ⟨_,X,hX,family u π e,family_nonempty u π e,
    fun _ _ _ h h' ↦ family_disjoint u π e hu h h',
    proper_hollow u π e hr,count_mod u π e hp (s := s) rfl hm hf,misses u π e hu ?_⟩
  intro f
  obtain ⟨g,hg'⟩ := hg f
  obtain ⟨a,ha,hna,hga⟩ := hk K palette_bound g
  obtain ⟨x,hx,he,he'⟩ := hg' a ha hna
  refine ⟨x,hx,hπ x hx,?_,?_⟩
  · intro h
    exact hna fun i j ↦ (he i).symm.trans ((congrArg π (h i j)).trans (he j))
  · exact fun i j ↦ (he' i).trans ((hga i j).trans (he' j).symm)

/-- A hollow selection would already give a cover by one hollow set. -/
theorem no_selection {p r C : ℕ} [Fact p.Prime] {X : Type}
    {S : X → Set (Space p r)} (hC : 0 < C) (h : Misses S C) :
    ¬ ∃ v : X → Space p r, (∀ x, v x ∈ S x) ∧ Hollow p v := by
  rintro ⟨v,hv,hh⟩
  have hr : Hollow p (fun y : ↥(Set.range v) ↦ y.val) := by
    intro a ha
    have he (i : Fin p) : ∃ x, v x = (a i).val := (a i).property
    choose x hx using he
    have he' : (∑ i, v (x i)) = 0 := by simp only [hx]; exact ha
    intro i j
    exact Subtype.ext ((hx i).symm.trans ((congrArg v (hh x he' i j)).trans (hx j)))
  obtain ⟨x,hx⟩ := h (fun _ ↦ Set.range v) (fun _ ↦ hr)
  exact hx (v x) (hv x) ⟨0,hC⟩ ⟨x,rfl⟩

assert_kernel_only obstruction
assert_kernel_only no_selection

end EmptySimplex.Leap.Selection
