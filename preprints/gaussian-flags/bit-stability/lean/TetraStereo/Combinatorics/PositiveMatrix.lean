import TetraStereo.Combinatorics.PositiveMoment

/-! # A covariance matrix between two independent-coordinate charts

All cross entries are nonnegative, even when the two charts use different
blocks. The pairing of positive schedules dominates the entire weighted
matrix sum. The bound does not use a joint law on three or more readings.
-/
namespace Graviterra.GridMetric
open SignedOrbit SignedSelection RankForcing RankForcing.Table Replication
noncomputable section
variable {S : Rules} (h : Output S) {ι κ : Type} (u : ι ↪ ℕ) (v : κ ↪ ℕ)
  (f g : Perm) [DecidableEq ι] [DecidableEq κ]
local notation "G" => realized S

def entry (i j : ℕ) := cross (G) (wire h f i true) (wire h g j true)

theorem entry_nonneg (i j : ℕ) : 0 ≤ entry h f g i j := positive_cross h f g i j

theorem entry_le_one (i j : ℕ) : entry h f g i j ≤ 1 := by
  have p := cost_nonneg (G) (wire h f i true) (wire h g j true)
  rw [sq_expansion,wire_energy,wire_energy] at p
  unfold entry
  linarith only [p]

lemma positive_scaled {a : ℝ} (ha : 0 ≤ a) (i : ℕ) :
    relabel h f (component h i a) = scale (G) a (wire h f i true) := by
  rw [component_pos h i ha,← mul_one f,← wire_relabel h f 1 i true,mul_one]
  exact (rigid (R := S) ⟨rename f,h.action f⟩).scale a ha _

lemma relabel_linear_lower (A : Flag (termRank S)) (x : ι → ℝ)
    (l : List ι) (hl : l.Nodup) :
    ∑ i ∈ l.toFinset, cross (G) A (relabel h f (component h (u i) (x i))) ≤
      cross (G) A (relabel h f (linear h u l x)) := by
  induction l with
  | nil =>
    have z : relabel h f (origin (G)) = origin (G) :=
      (rigid (R := S) ⟨rename f,h.action f⟩).zero
    rw [List.toFinset_nil,Finset.sum_empty,
      show linear h u [] x = origin (G) from rfl,z,cross_origin]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp hl
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using a),linear_cons]
    unfold relabel
    rw [act_add]
    exact (add_le_add le_rfl (ih b)).trans (cross_add _ _ _ _)

theorem matrix_lower (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    {l : List ι} {m : List κ} (hl : l.Nodup) (hm : m.Nodup) :
    ∑ i ∈ l.toFinset, ∑ j ∈ m.toFinset, x i * y j * entry h f g (u i) (v j) ≤
      cross (G) (relabel h f (linear h u l x)) (relabel h g (linear h v m y)) := by
  rw [cross_symm]
  refine le_trans ?_ (relabel_linear_lower h u f _ x l hl)
  refine Finset.sum_le_sum fun i _ => ?_
  rw [cross_symm]
  refine le_trans ?_ (relabel_linear_lower h v g _ y m hm)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [positive_scaled h f (hx i),positive_scaled h g (hy j),cross_scale _ _ _ (hx i) (hy j)]
  exact le_rfl

#print axioms entry_nonneg
#print axioms entry_le_one
#print axioms positive_scaled
#print axioms matrix_lower
end
end Graviterra.GridMetric
