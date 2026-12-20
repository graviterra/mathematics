import TetraStereo.Combinatorics.GridMetricContraction

/-! # Cancellation and opposite sums from the metric

An opposite pair cancels through a third flag precisely when its two
cross moments against that flag cancel. This yields opposite sums on
orthogonal blocks even though addition need not be associative.
-/
namespace Graviterra.GridMetric
open Replication
noncomputable section

variable {L : Type*} [CompleteLattice L] {R : Rank L} (G : Geometry R)
  {A A' B B' : Flag R}

theorem cross_origin (A : Flag R) : cross G A (origin G) = 0 := by
  linarith only [sq_expansion G A (origin G), sq_same G (origin G)]

theorem opposite_energy (ha : plus G A A' = origin G) :
    sq G A (origin G) = sq G A' (origin G) := by
  have u := plus_left G A A'
  have v := plus_right G A A'
  rw [ha, sq_symm, radial G _ _ _ (by norm_num), sq_same] at u v
  linarith only [u, v]

theorem opposite_cross (ha : plus G A A' = origin G) :
    cross G A A' = - sq G A (origin G) := by
  have e := plus_energy G A A'
  rw [ha, sq_same] at e
  linarith only [e, opposite_energy G ha]

theorem opposite_bound (ha : plus G A A' = origin G) (P : Flag R) :
    cross G P A + cross G P A' ≤ 0 := by
  have h := cross_add G P A A'
  rwa [ha, cross_origin] at h

private lemma double_sq (X Y : Flag R) :
    sq G X (scale G 2 Y) = sq G X (origin G) + 4 * sq G Y (origin G) - 4 * cross G X Y := by
  rw [sq_symm, radial G _ _ _ (by norm_num), sq_symm G Y X, sq_expansion G X Y]
  ring

theorem cancel_iff (ha : plus G A A' = origin G) (B : Flag R) :
    plus G (plus G A B) A' = B ↔ cross G A B + cross G A' B = 0 := by
  have w := plus_energy G A B
  have a := opposite_energy G ha
  constructor
  · intro e
    have d := plus_right G (plus G A B) A'
    rw [e, double_sq, sq_expansion G (plus G A B) A'] at d
    have k := plus_energy G (plus G A B) A'
    rw [e] at k
    linarith only [d, k, w, a, cross_symm G B A']
  intro u
  have lower : 4 * sq G A (origin G) + sq G B (origin G) + 4 * cross G A B ≤
      sq G (plus G A B) A' := by
    rw [sq_expansion G (plus G A B) A']
    linarith only [w, a, cross_add G A A B, cross_self G A,
      opposite_bound G ha (plus G A B), cross_symm G A (plus G A B)]
  symm
  apply sum_forced
  · rw [double_sq]
    linarith only [lower, w, cross_add G B A B, cross_self G B, cross_symm G B A]
  · rw [double_sq]
    linarith only [lower, a, u, cross_symm G B A']

theorem orthogonal_cancel (ha : plus G A A' = origin G)
    (ab : cross G A B = 0) (ab' : cross G A' B = 0) :
    plus G (plus G A B) A' = B :=
  (cancel_iff G ha B).mpr (by rw [ab, ab', add_zero])

/-- Three consecutive balanced comparisons suffice. -/
theorem balanced_opposite (ha : plus G A A' = origin G) (hb : plus G B B' = origin G)
    (u : cross G A B + cross G A' B = 0) (v : cross G A' B' = cross G A B) :
    plus G (plus G A B) (plus G A' B') = origin G := by
  have cancel := (cancel_iff G ha B).mpr u
  have h := cross_add G (plus G A' B') (plus G A B) A'
  rw [cancel] at h
  apply (sq_sep G _ _).mp
  apply le_antisymm _ (cost_nonneg G _ _)
  rw [plus_energy, plus_energy, plus_energy]
  linarith only [h, opposite_bound G hb (plus G A' B'), opposite_energy G ha,
    opposite_energy G hb, cross_add G A' A' B', cross_add G B' A' B', cross_self G A',
    cross_self G B', cross_symm G A' (plus G A' B'), cross_symm G B' (plus G A' B'),
    cross_symm G B' A', cross_symm G (plus G A B) (plus G A' B'), v]

theorem orthogonal_opposite (ha : plus G A A' = origin G) (hb : plus G B B' = origin G)
    (ab : cross G A B = 0) (ab' : cross G A' B = 0)
    (_a'b : cross G A B' = 0) (a'b' : cross G A' B' = 0) :
    plus G (plus G A B) (plus G A' B') = origin G :=
  balanced_opposite G ha hb (by rw [ab, ab', add_zero]) (a'b'.trans ab.symm)

#print axioms cross_origin
#print axioms opposite_energy
#print axioms opposite_cross
#print axioms opposite_bound
#print axioms cancel_iff
#print axioms orthogonal_cancel
#print axioms balanced_opposite
#print axioms orthogonal_opposite
end
end Graviterra.GridMetric
