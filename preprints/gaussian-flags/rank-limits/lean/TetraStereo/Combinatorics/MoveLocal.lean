import TetraStereo.Combinatorics.MoveSubgroup

/-! # A finite-label criterion for membership in the action group

At each tolerance, eventually along the chosen filter, one may select
a fresh symmetry. No simultaneous choice over all labels, convergence
of the symmetries, or rate of convergence is necessary.
-/
namespace Graviterra.Passage.Series
open Filter Topology RankForcing GridMetric Replication
noncomputable section
variable {S : SignedSelection.Rules} {h : SignedSelection.Output S} {ι : Type}
  (X : Series h ι) {L : Filter ℕ} {g : Equiv.Perm ι}
local notation "G" => realized S

theorem local_moves (tends : L ≤ atTop) :
    g ∈ X.movesGroup L ↔ ∀ I : Finset ι, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in L,
      ∃ σ : Term.rankPermutations S,
      ∀ i ∈ I, sq (G) (X.value k (g i)) (act σ (X.value k i)) < ε := by
  classical
  constructor
  · intro m I ε he
    obtain ⟨σ,u⟩ := m I
    have e : ∀ᶠ k in L, ∀ i ∈ I, sq (G) (X.value k (g i)) (act (σ k) (X.value k i)) < ε :=
      (eventually_all_finset I).mpr fun i hi => (u i hi).eventually (gt_mem_nhds he)
    exact e.mono fun k p => ⟨σ k,p⟩
  intro m I
  let P := fun (k n : ℕ) => ∃ σ : Term.rankPermutations S,
    ∀ i ∈ I, sq (G) (X.value k (g i)) (act σ (X.value k i)) < width n
  let best := fun k => Nat.findGreatest (P k) k
  let σ := fun k => if e : P k (best k) then e.choose else 1
  refine ⟨σ,fun i hi => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨n,e⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds he)).exists
  filter_upwards [(eventually_ge_atTop n).filter_mono tends,m I _ (width_pos n)] with k hk v
  have ok : P k (best k) := Nat.findGreatest_spec (P := P k) hk v
  have le : n ≤ best k := Nat.le_findGreatest (P := P k) hk v
  have lower : width (best k) ≤ width n :=
    one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr le) le_rfl)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (cost_nonneg _ _ _)]
  dsimp only [σ]
  rw [dif_pos ok]
  exact (ok.choose_spec i hi).trans_le (lower.trans e.le)

/-- Finite agreement with products of known relabelings suffices. -/
theorem finite_agreement {A : Set (Equiv.Perm ι)}
    (gens : ∀ p ∈ A, p ∈ X.movesGroup L)
    (agree : ∀ I : Finset ι, ∃ p ∈ Subgroup.closure A, ∀ i ∈ I, p i = g i) :
    g ∈ X.movesGroup L := by
  intro I
  obtain ⟨p,hp,q⟩ := agree I
  have le : Subgroup.closure A ≤ X.movesGroup L := by
    rw [Subgroup.closure_le]
    exact fun _ u => gens _ u
  have mp : p ∈ X.movesGroup L := le hp
  obtain ⟨σ,u⟩ := mp I
  exact ⟨σ,fun i hi => q i hi ▸ u i hi⟩

#print axioms local_moves
#print axioms finite_agreement
end
end Graviterra.Passage.Series
