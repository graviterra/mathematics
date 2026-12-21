import TetraStereo.Combinatorics.ProductSplit
import TetraStereo.Combinatorics.SampleExpressions

/-! # Product addition with one common rank action for all the paths -/
namespace Graviterra.LossGrid.Join
open CubeAdapt GridMetric Radix Fintype FrameRoute Passage
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (c : Clock) (A : ι → Type)
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
variable {A} {P : ∀ i, ℝ → Setoid (A i)} (B : ∀ i, Code (P i))
    (u : ∀ k, Fin (c.width k (card (∀ i, A i))) ↪ ℕ)
variable {S : SignedSelection.Rules} (h : SignedSelection.Output S)
local notation "Y" => Family.series (universeOf h)
local notation "readout" => Series.reading (Family.series (universeOf h))
open RankForcing RankForcing.Table
local notation "Z" => realized (Series.target (Family.series (universeOf h)))

theorem product_read (p : ∀ i, Path (P i)) {l : List ι} (nd : l.Nodup)
    (all : ∀ i, i ∈ l) :
    act (Sample.action h (move c u)) (reading h c u (product_path p)) =
      readout (sampleSum h (fun i => sample h c (row c A u i) (p i)) l) := by
  let D := fun i => Classical.choice (exists_code (p i))
  let C := Classical.choice (exists_code (product_path p))
  rw [via h c u _ C,same c D u h C,Sample.action_read]
  apply congrArg (Y).reading
  apply Sample.stage_ext
  intro k
  rw [sampleSum_stage]
  exact stage c D u h k nd all

theorem product_sum (p : ∀ i, Path (P i)) {l : List ι} (nd : l.Nodup)
    (all : ∀ i, i ∈ l) :
    act (Sample.action h (move c u)) (reading h c u (product_path p)) =
      Sample.sumList (Z) (fun i => reading h c (row c A u i) (p i)) l :=
  (product_read c u h p nd all).trans (sampleSum_read h _ _)

theorem product_tests {κ : Type} {Q : κ → ∀ i, ℝ → Setoid (A i)}
    (p : ∀ j i, Path (Q j i)) {l : List ι} (nd : l.Nodup) (all : ∀ i, i ∈ l) :
    Sample.AllTests (fun j => sample h c u (product_path (p j)))
      (fun j => sampleSum h (fun i => sample h c (row c A u i) (p j i)) l) :=
  Sample.action_tests (Sample.action h (move c u)) fun j => product_read c u h (p j) nd all

#print axioms product_read
#print axioms product_sum
#print axioms product_tests
end
end Graviterra.LossGrid.Join
