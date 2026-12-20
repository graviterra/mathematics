import TetraStereo.Combinatorics.PositiveMatrix

/-! # A dimension-free comparison for mixed charts

Any pairing between the two coordinate systems can be used. The
coordinate errors enter as a weighted sum of squares. The two families
need not be independent of each other or have matching bit supports.
-/
namespace Graviterra.GridMetric
open SignedOrbit SignedSelection RankForcing RankForcing.Table Replication
noncomputable section
variable {S : Rules} (h : Output S) {ι : Type} [Fintype ι] [DecidableEq ι]
  (u v : ι ↪ ℕ) (f g : Perm)
local notation "G" => realized S

def mixed (x : ι → ℝ) := relabel h f ((standardFlat h u).read x)

lemma mixed_energy (x : ι → ℝ) :
    sq (G) (mixed h u f x) (origin (G)) = ∑ i, x i ^ 2 := by
  have a : relabel h f (origin (G)) = origin (G) :=
    (rigid (R := S) ⟨rename f,h.action f⟩).zero
  rw [mixed,← a]
  unfold relabel sq
  rw [act_law]
  have e : (standardFlat h u).read 0 = origin (G) := (standardFlat h u).zero
  rw [← e]
  simpa only [Pi.zero_apply,sub_zero] using (standardFlat h u).euclid x 0

theorem mixed_lower (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    ∑ i, ∑ j, x i * y j * entry h f g (u i) (v j) ≤
      cross (G) (mixed h u f x) (mixed h v g y) := by
  let l : List ι := Finset.univ.toList
  have d : l.Nodup := Finset.nodup_toList _
  simpa only [l,Finset.toList_toFinset] using matrix_lower h u v f g x y hx hy d d

theorem mixed_diagonal (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    ∑ i, x i * y i * entry h f g (u i) (v i) ≤
      cross (G) (mixed h u f x) (mixed h v g y) := by
  refine le_trans ?_ (mixed_lower h u v f g x y hx hy)
  refine Finset.sum_le_sum fun i _ => ?_
  exact Finset.single_le_sum (f := fun j => x i * y j * entry h f g (u i) (v j))
    (fun j _ => mul_nonneg (mul_nonneg (hx i) (hy j)) (entry_nonneg h f g _ _))
    (Finset.mem_univ i)

theorem paired_cost (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    sq (G) (mixed h u f x) (mixed h v g y) ≤
      ∑ i, ((x i - y i)^2 + x i*y i*sq (G) (wire h f (u i) true) (wire h g (v i) true)) := by
  rw [sq_expansion,mixed_energy,mixed_energy]
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (mixed_diagonal h u v f g x y hx hy) (by norm_num : (0:ℝ) ≤ 2)) _) ?_
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq_expansion,wire_energy,wire_energy,entry]
  exact le_of_eq (by ring)

theorem equal_cost (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) {δ : ℝ}
    (b : ∀ i, x i ≠ 0 → sq (G) (wire h f (u i) true) (wire h g (v i) true) ≤ δ) :
    sq (G) (mixed h u f x) (mixed h v g x) ≤ (∑ i, x i ^ 2) * δ := by
  refine (paired_cost h u v f g x x hx hx).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases z : x i = 0
  · simp [z]
  simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,pow_two] using
    mul_le_mul_of_nonneg_left (b i z) (mul_nonneg (hx i) (hx i))

#print axioms mixed_energy
#print axioms mixed_lower
#print axioms mixed_diagonal
#print axioms paired_cost
#print axioms equal_cost
end
end Graviterra.GridMetric
