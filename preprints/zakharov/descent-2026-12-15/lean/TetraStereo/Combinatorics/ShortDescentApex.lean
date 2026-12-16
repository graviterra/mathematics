import TetraStereo.Combinatorics.ShortDescentThin

/-!
# Only inclusion-maximal silent supports can be needed

At every active support either two independent directions are
available or a direction inherited from any active enlargement is
forced. Thus the only directions to normalize occur at maximal
supports. Maximality depends just on the base coordinates.
-/
namespace Zakharov.Transport.Plane
open Finset

variable {ι K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    [DecidableEq ι] {B : ι → Fin 3 → ZMod p} {X : ι → Fin 2 → K} {S : Finset ι}

def Apex (B : ι → Fin 3 → ZMod p) (S : Finset ι) : Prop :=
  Active B S ∧ ∀ T, S ⊆ T → Active B T → S = T

def Essential (B : ι → Fin 3 → ZMod p) (X : ι → Fin 2 → K) (u : Fin 2 → K) : Prop :=
  u ≠ 0 ∧ ∃ S, Apex B S ∧ Forced B X S u

omit [Fact p.Prime] [Algebra (ZMod p) K] in
theorem Active.extend [Fintype ι] (hs : Active B S) :
    ∃ T, S ⊆ T ∧ Apex B T := by
  classical
  let D := univ.filter (fun T : Finset ι => S ⊆ T ∧ Active B T)
  obtain ⟨T,ht,hmax⟩ := exists_max_image D card
    ⟨S,mem_filter.mpr ⟨mem_univ _,Subset.rfl,hs⟩⟩
  obtain ⟨_,le,ha⟩ := mem_filter.mp ht
  refine ⟨T,le,ha,fun R hr har => eq_of_subset_of_card_le hr ?_⟩
  exact hmax R (mem_filter.mpr ⟨mem_univ _,le.trans hr,har⟩)

omit [Fact p.Prime] [Algebra (ZMod p) K] [DecidableEq ι] in
theorem wedge_zero_of_common {x y z : Fin 2 → K} (nz : z ≠ 0)
    (hx : wedge z x = 0) (hy : wedge z y = 0) : wedge x y = 0 := by
  by_contra ne
  apply nz
  funext j
  apply (mul_eq_zero.mp (show z j * wedge x y = 0 from ?_)).resolve_right ne
  unfold wedge at *
  fin_cases j
  · change z 0 * _ = _
    linear_combination x 0 * hy - y 0 * hx
  · change z 1 * _ = _
    linear_combination x 1 * hy - y 1 * hx

theorem alternatives [Fintype ι] (h : Readout p (point B X)) (hs : Active B S) :
    (∃ u v, On B X S u ∧ On B X S v ∧ wedge u v ≠ 0) ∨
    (∃ u, Essential B X u ∧ Forced B X S u) := by
  by_cases two : ∃ u v, On B X S u ∧ On B X S v ∧ wedge u v ≠ 0
  · exact .inl two
  push Not at two
  obtain ⟨T,sub,ht⟩ := hs.extend
  obtain ⟨f,hf,hz,hm⟩ := ht.1
  obtain ⟨u,hu,nh⟩ := obtain_direction h f hf hz hm
  have ne : u ≠ 0 := fun e => nh (by simp [e,pair])
  have restrict := hu.restrict sub
  exact .inr ⟨u,⟨ne,T,ht,hu,fun v hv => two _ _ restrict (hv.restrict sub)⟩,
    restrict,fun v hv => two _ _ restrict hv⟩

theorem no_joint {u v : Fin 2 → K} {T : Finset ι}
    (h : Readout p (point B X)) (hu : Forced B X S u) (hv : Forced B X T v)
    (ne : wedge u v ≠ 0) (R : Finset ι) (hs : S ⊆ R) (ht : T ⊆ R) : ¬ Active B R := by
  rintro ⟨f,hf,hz,mix⟩
  obtain ⟨w,hw,nw⟩ := obtain_direction h f hf hz mix
  apply ne
  apply wedge_zero_of_common (z:=w) (fun e => nw (by simp [e,pair]))
  · have eq := hu.2 _ (hw.restrict hs)
    unfold wedge at *
    linear_combination -eq
  · have eq := hv.2 _ (hw.restrict ht)
    unfold wedge at *
    linear_combination -eq

assert_kernel_only Active.extend
assert_kernel_only alternatives
assert_kernel_only no_joint
end Zakharov.Transport.Plane
