import TetraStereo.Combinatorics.ScopeGlue
import TetraStereo.Combinatorics.ScopePull
import TetraStereo.Combinatorics.SampleDiagram

/-! # A global rank table for diagrams with locally defined readings -/
namespace Graviterra.Scope
open Passage RankForcing RankForcing.Table GridMetric
noncomputable section
variable {ι κ : Type} [DecidableEq ι] {S : SignedSelection.Rules} {h : SignedSelection.Output S}
local notation "Y" => Family.series (universeOf h)

structure Charts (h : SignedSelection.Output S) (ι κ : Type) where
  dom : κ → Finset ι
  eval : Finset ι → κ → Sample h
  fit : ∀ {s t : Finset ι}, s ⊆ t → ∀ {J : Type} (f : J → κ), (∀ j, dom (f j) ⊆ s) →
    Sample.SameRanks (fun j => eval s (f j)) (fun j => eval t (f j))

namespace Charts
variable (D : Charts h ι κ)

def atlas : Atlas ι (κ × ℝ) where
  home i := D.dom i.1
  chart s := pull (Y).realRules (Prod.map (D.eval s) id)
  agree := by
    intro s t le J f fits n a
    let g := fun j => (f j).1
    let k := fun j => (j,(f j).2)
    have z := (D.fit le g fits).2 (a.reindex k)
    change (Y).realRules.r ((a.reindex f).reindex (Prod.map (D.eval s) id)) =
      (Y).realRules.r ((a.reindex f).reindex (Prod.map (D.eval t) id))
    rw [reindex_twice,reindex_twice] at z ⊢
    exact z

def globalTable := D.atlas.table

theorem compute {n : ℕ} (a : Term (κ × ℝ) n) {s : Finset ι}
    (e : footprint D.atlas.home a ⊆ s) :
    D.globalTable.r a = (Y).realRules.r (a.reindex (Prod.map (D.eval s) id)) :=
  D.atlas.on_chart a e

theorem compute_family {J : Type} (f : J → κ) {s : Finset ι} (e : ∀ i, D.dom (f i) ⊆ s)
    {n : ℕ} (a : Term (J × ℝ) n) :
    D.globalTable.r (a.reindex (Prod.map f id)) =
      (Y).realRules.r (a.reindex (Prod.map (D.eval s ∘ f) id)) := by
  have sub : footprint D.atlas.home (a.reindex (Prod.map f id)) ⊆ s := by
    induction a with
    | zero | all => exact Finset.empty_subset _
    | gen i => exact e i.1
    | join _ _ x y | meet _ _ x y => exact Finset.union_subset x y
    | push _ _ x | pull _ _ x => exact x
  rw [D.compute _ sub,reindex_twice]
  rfl

#print axioms atlas
#print axioms globalTable
#print axioms compute
#print axioms compute_family
end Charts
end
end Graviterra.Scope
