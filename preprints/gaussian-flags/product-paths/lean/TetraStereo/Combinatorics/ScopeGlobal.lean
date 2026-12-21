import TetraStereo.Combinatorics.ScopeQuotient
import TetraStereo.Combinatorics.ScopePair
import TetraStereo.Combinatorics.ScopeAction
import TetraStereo.Combinatorics.ProductScale

/-! # The disjoint sum law in one geometry across all finite supports -/
namespace Graviterra.Scope
open Passage RankForcing RankForcing.Table GridMetric LossGrid Radix
noncomputable section
variable {ι : Type} [DecidableEq ι] {S : SignedSelection.Rules} (h : SignedSelection.Output S)
    (c : Clock) (A : ι → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
open CubeAdapt
local notation "D" => model h c A
local notation "G" => realized (Charts.globalTable (model h c A))
local notation "Y" => Family.series (universeOf h)

theorem F_disjoint (x y : Name A) (d : Disjoint x.support y.support) :
    F h c A (element A (x.joined y d)) =
      plus (G) (F h c A (element A x)) (F h c A (element A y)) := by
  apply ((D).sum (x := x) (y := y) (z := x.joined y d)
    (s := x.support ∪ y.support) Finset.subset_union_left Finset.subset_union_right
    (Finset.Subset.refl _)).mpr
  exact x.joined_read y d h c (naturalBits c _)

theorem F_move (g : (D).motions) (x : Name A) :
    act ((D).rankMove g) (F h c A (element A x)) = F h c A (element A (g.val x)) :=
  (D).move_flag g x

variable {s : Finset ι} {P Q T : ℝ → Setoid (Box A s)}

def present (s : Finset ι) {P : ℝ → Setoid (Box A s)} (p : Path P) : Name A :=
  ⟨s,P,p⟩

theorem native (p : Path P) :
    view h c A s (present A s p) = sample h c (naturalBits c (Box A s)) p := by
  let x := present A s p
  have e : x.level s = P := x.level_self
  exact (show ∀ {U V : ℝ → Setoid (Box A s)} (a : Path U) (b : Path V), U = V →
      sample h c (naturalBits c (Box A s)) a = sample h c (naturalBits c (Box A s)) b from
    by rintro U _ a b rfl; rfl) (x.valid s) p e

def onBox (s : Finset ι) {P : ℝ → Setoid (Box A s)} (p : Path P) :=
  F h c A (element A (present A s p))

theorem F_sum (p : Path P) (q : Path Q) (t : Path T)
    (chain : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a) (sum : ChainFactor.SumLaw P Q T) :
    onBox h c A s t = plus (G) (onBox h c A s p) (onBox h c A s q) := by
  apply ((D).sum (x := present A s p) (y := present A s q) (z := present A s t)
    (s := s) (Finset.Subset.refl _) (Finset.Subset.refl _) (Finset.Subset.refl _)).mpr
  change (Y).reading (view h c A s (present A s t)) =
    plus (realized (Y).target) ((Y).reading (view h c A s (present A s p)))
      ((Y).reading (view h c A s (present A s q)))
  rw [native,native,native]
  exact addition h c _ p q chain sum

theorem F_dilate (p : Path P) (r : ℝ) (hr : 0 < r) :
    onBox h c A s (dilate_path p r hr) = scale (G) r (onBox h c A s p) := by
  let q := dilate_path p r hr
  apply ((D).rescale (x := present A s p) (y := present A s q) (s := s)
    (Finset.Subset.refl _) (Finset.Subset.refl _) hr.le).mpr
  change (Y).reading (view h c A s (present A s q)) =
    scale (realized (Y).target) r ((Y).reading (view h c A s (present A s p)))
  rw [native,native]
  exact reading_dilate h c _ p r hr

#print axioms F_disjoint
#print axioms F_move
#print axioms native
#print axioms F_sum
#print axioms F_dilate
end
end Graviterra.Scope
