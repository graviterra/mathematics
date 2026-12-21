import TetraStereo.Combinatorics.ScopePath
import TetraStereo.Combinatorics.ScopeCharts

/-! # A single rank model for all finite supports of an arbitrary family -/
namespace Graviterra.Scope
open Passage RankForcing RankForcing.Table GridMetric LossGrid Radix
noncomputable section
variable {ι : Type} [DecidableEq ι] {S : SignedSelection.Rules} (h : SignedSelection.Output S)
    (c : Clock) (A : ι → Type) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

def view (s : Finset ι) (x : Name A) :=
  sample h c (naturalBits c (Box A s)) (x.valid s)

def model : Charts h ι (Name A) where
  dom := Name.support
  eval := view h c A
  fit := by
    intro s t m J f sub
    have eq := support_tests h c (Scope.split A m) (naturalBits c (Box A t))
      (naturalBits c (Box A s)) (fun j => (f j).valid s) (fun j => (f j).valid t)
      (fun j => (f j).grow (sub j) m)
    exact ⟨fun a => (eq.columns.1 a).symm,fun a => (eq.columns.2 a).symm⟩

theorem common {s : Finset ι} {J : Type} (x : J → Name A)
    (fits : ∀ j, (x j).support ⊆ s) {n : ℕ} (a : Term (J × ℝ) n) :
    (model h c A).globalTable.r (a.reindex (Prod.map x id)) =
      (Family.series (universeOf h)).realRules.r
        (a.reindex (Prod.map (fun j => view h c A s (x j)) id)) :=
  (model h c A).compute_family x fits a

#print axioms view
#print axioms model
#print axioms common
end
end Graviterra.Scope
