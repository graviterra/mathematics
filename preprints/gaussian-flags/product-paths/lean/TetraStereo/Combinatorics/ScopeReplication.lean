import TetraStereo.Combinatorics.ProductReplication
import TetraStereo.Combinatorics.ScopeModel

/-! # A single global table measures both sides of a replication

The two finite supports can overlap. Alphabet bijections, including
separate numberings on different copies, belong to the charts at either
end. Each chart must be shared by all columns.
-/
namespace Graviterra.Scope
open Passage RankForcing RankForcing.Table GridMetric LossGrid Radix
noncomputable section
variable {ι : Type} [DecidableEq ι] {S : SignedSelection.Rules} (h : SignedSelection.Output S)
    (c : Clock) (A : ι → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
open CubeAdapt LossGrid.Join
variable {J : Type} {s t : Finset ι} {x y : J → Name A}

theorem in_chart {X : Type} [Fintype X] [Nonempty X] (e : Box A s ≃ X)
    {P : J → ℝ → Setoid X} (p : ∀ j, Path (P j))
    (fits : ∀ j, (x j).support ⊆ s)
    (same : ∀ j a v w, ((x j).level s a).r v w ↔ (P j a).r (e v) (e w))
    {n : ℕ} (b : Term (J × ℝ) n) :
    (model h c A).globalTable.r (b.reindex (Prod.map x id)) =
      (Family.series (universeOf h)).realRules.r
        (b.reindex (Prod.map (fun j => sample h c (naturalBits c X) (p j)) id)) :=
  (common h c A x fits b).trans
    ((equiv_any_tests h c (naturalBits c _) (naturalBits c X) e
      (fun j => (x j).valid s) p same).columns.2 b)

theorem replicate {d : ℕ} (B : Fin d → Type) [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    (q : Fin d → ℕ) (hd : 0 < d) (hq : ∀ i, 0 < q i)
    (e : Box A s ≃ (∀ i, B i)) (f : Box A t ≃ (∀ i, Fin (q i) → B i))
    {P : J → ∀ i, ℝ → Setoid (B i)} (p : ∀ j i, Path (P j i))
    (sx : ∀ j, (x j).support ⊆ s) (ty : ∀ j, (y j).support ⊆ t)
    (input : ∀ j a v w, ((x j).level s a).r v w ↔
      ∀ i, (P j i a).r (e v i) (e w i))
    (output : ∀ j a v w, ((y j).level t a).r v w ↔
      ∀ i k, (P j i (a / (Real.sqrt (q i))⁻¹)).r (f v i k) (f w i k))
    {n : ℕ} (b : Term (J × ℝ) n) :
    (model h c A).globalTable.r (b.reindex (Prod.map x id)) =
      (model h c A).globalTable.r (b.reindex (Prod.map y id)) := by
  let r := fun j i (_ : Fin (q i)) => p j i
  have m := product_replication h c B q (naturalBits c _) (naturalBits c _) p r
    (fun _ => 1) hd hq (fun _ _ _ _ _ _ => Iff.rfl)
  exact (in_chart h c A e (fun j => product_path (p j)) sx input b).trans
    ((m.columns.2 b).trans (in_chart h c A f
      (fun j => product_path (fun i => packet B q hq (i := i) (r j i))) ty output b).symm)

#print axioms in_chart
#print axioms replicate
end
end Graviterra.Scope
