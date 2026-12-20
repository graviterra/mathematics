import TetraStereo.Combinatorics.GridAxis

/-! Real signed coefficients are realized using the two distinct signs.
Orthogonality only uses disjointness for a pair of different bits. -/
namespace Graviterra.GridMetric
open Replication RankForcing RankForcing.Table SignedOrbit SignedSelection
noncomputable section
variable {S : Rules} (h : Output S)
local notation "G" => realized S

def component (i : ℕ) (x : ℝ) :=
  if 0 ≤ x then scale (G) x (wire h 1 i true) else scale (G) (-x) (wire h 1 i false)

lemma component_pos (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    component h i x = scale (G) x (wire h 1 i true) := if_pos hx

lemma component_nonpos (i : ℕ) {x : ℝ} (hx : x ≤ 0) :
    component h i x = scale (G) (-x) (wire h 1 i false) := by
  rcases hx.eq_or_lt with e|e
  · subst x
    rw [component_pos h i le_rfl,neg_zero,scale_nonpos _ le_rfl,scale_nonpos _ le_rfl]
  exact if_neg (not_le.mpr e)

lemma component_opp (i : ℕ) (x : ℝ) :
    plus (G) (component h i x) (component h i (-x)) = origin (G) := by
  rcases le_total 0 x with hx|hx
  · rw [component_pos h i hx,component_nonpos h i (neg_nonpos.mpr hx),neg_neg,
      ← scale_plus,wire_opposite,scale_origin]
  have comm (A B : Flag (termRank S)) : plus (G) A B = plus (G) B A :=
    Flag.ext fun _ => sumComm _ _ _
  rw [comm,component_pos h i (neg_nonneg.mpr hx),component_nonpos h i hx,
    ← scale_plus,wire_opposite,scale_origin]

lemma component_generated (i : ℕ) (x : ℝ) : Generated h (component h i x) := by
  rcases le_total 0 x with p|p
  · rw [component_pos h i p]; exact .scaled (.basic _) p
  rw [component_nonpos h i p]; exact .scaled (.basic _) (neg_nonneg.mpr p)

lemma component_here (i : ℕ) (x : ℝ) : Based {i} (component h i x) := by
  have w (s : Bool) : Based {i} (wire h 1 i s) := by
    unfold wire
    rw [rename_one,Equiv.Perm.one_apply]
    exact basedPrimitive h (mark_supported (by simp) _ _)
  unfold component
  split
  · exact (w _).scale _
  · exact (w _).scale _

theorem component_apart {i j : ℕ} (d : i ≠ j) (x y : ℝ) :
    cross (G) (component h i x) (component h j y) = 0 :=
  center_cross h (by simpa using d : Disjoint ({i} : Finset ℕ) {j})
    (component_here h i x) (component_here h j y)
    (generatedCenter (component_generated h i x)) (generatedCenter (component_generated h j y))

lemma cross_scale {L : Type*} [CompleteLattice L] {R : Rank L} (D : Geometry R)
    (A B : Flag R) {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    cross D (scale D x A) (scale D y B) = x*y*cross D A B := by
  have e := sq_expansion D (scale D x A) (scale D y B)
  rw [sq_scales D _ _ a b,radial D A _ _ a,radial D B _ _ b,sq_same,
    sq_expansion D A B] at e
  linarith only [e]

theorem component_moment (i : ℕ) (x y : ℝ) :
    cross (G) (component h i x) (component h i y) = x*y := by
  rcases le_total 0 x with a|a <;> rcases le_total 0 y with b|b
  · rw [component_pos h i a,component_pos h i b,cross_scale _ _ _ a b,wire_cross]; simp
  · rw [component_pos h i a,component_nonpos h i b,cross_scale _ _ _ a (neg_nonneg.mpr b),wire_cross]; simp
  · rw [component_nonpos h i a,component_pos h i b,cross_scale _ _ _ (neg_nonneg.mpr a) b,wire_cross]; simp
  · rw [component_nonpos h i a,component_nonpos h i b,
      cross_scale _ _ _ (neg_nonneg.mpr a) (neg_nonneg.mpr b),wire_cross]; simp

#print axioms component_opp
#print axioms component_generated
#print axioms component_here
#print axioms component_apart
#print axioms cross_scale
#print axioms component_moment
end
end Graviterra.GridMetric
