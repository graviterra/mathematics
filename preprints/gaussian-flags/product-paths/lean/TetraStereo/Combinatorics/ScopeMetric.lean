import TetraStereo.Combinatorics.ScopeGlobal
import TetraStereo.Combinatorics.ScopeDelay

/-! # Every common chart preserves the metric, pairings and translations -/
namespace Graviterra.Scope
open Passage RankForcing RankForcing.Table GridMetric LossGrid Radix
noncomputable section
variable {ι : Type} [DecidableEq ι] {S : SignedSelection.Rules} (h : SignedSelection.Output S)
    (c : Clock) (A : ι → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
open CubeAdapt
local notation "D" => model h c A
local notation "G" => realized (Charts.globalTable (model h c A))
local notation "Y" => Family.series (universeOf h)
open CubeChart
variable {s : Finset ι} {P Q : ℝ → Setoid (Box A s)} (p : Path P) (q : Path Q)
local notation "Z" => realized (Series.target (Family.series (universeOf h)))
local notation "u" => naturalBits c (Box A s)

theorem on_law :
    law (G) (onBox h c A s p) (onBox h c A s q) =
      law (Z) (reading h c (u) p) (reading h c (u) q) := by
  have e := (D).pair_law (x := present A s p) (y := present A s q)
    (s := s) (Finset.Subset.refl _) (Finset.Subset.refl _)
  change _ = law (Z) ((Y).reading (view h c A s (present A s p)))
    ((Y).reading (view h c A s (present A s q))) at e
  rw [native,native] at e
  exact e

theorem on_distance :
    sq (G) (onBox h c A s p) (onBox h c A s q) =
      sq (Z) (reading h c (u) p) (reading h c (u) q) := by
  rw [GridMetric.sq,GridMetric.sq,on_law]

theorem F_pair (chain : ∀ a b, P a ≤ Q b ∨ Q b ≤ P a) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (e : Box A s ≃ (∀ i, Fin (d i))) (x y : Fin m → ℝ),
      (∀ i, 1 < d i) ∧ Antitone x ∧ Antitone y ∧ ChainFactor.Reads P x e ∧
      ChainFactor.Reads Q y e ∧
      sq (G) (onBox h c A s p) (onBox h c A s q) = ∑ i, rate (d i) * (x i - y i)^2 ∧
      cross (G) (onBox h c A s p) (onBox h c A s q) = ∑ i, rate (d i) * x i * y i := by
  rw [on_distance,cross,on_law]
  exact LossGrid.pair h c (u) p q chain

theorem F_delay (r : ℝ) :
    sq (G) (onBox h c A s (affine_path p one_pos r))
      (onBox h c A s (affine_path q one_pos r)) =
      sq (G) (onBox h c A s p) (onBox h c A s q) := by
  rw [on_distance,on_distance]
  exact common_delay r h c (u) p q

theorem F_translate (r : ℝ) :
    onBox h c A s (affine_path p one_pos r) = plus (G)
      (onBox h c A s (affine_path (zero_path (Box A s)) one_pos r)) (onBox h c A s p) := by
  apply F_sum
  · intro a b
    exact (zero_comparable P b ((a-r)/1)).symm
  refine ⟨affine_path p one_pos r,fun x y ne => ?_⟩
  rw [time_delay r p _ _ ne,time_delay r (zero_path _) _ _ ne,zero_loss _ _ ne,zero_add,add_comm]

#print axioms on_law
#print axioms on_distance
#print axioms F_pair
#print axioms F_delay
#print axioms F_translate
end
end Graviterra.Scope
