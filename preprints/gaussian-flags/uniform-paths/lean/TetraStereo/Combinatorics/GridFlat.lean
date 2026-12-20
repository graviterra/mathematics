import TetraStereo.Combinatorics.GridRealAxis

/-! # From the one-bit signed tests to actual Euclidean charts

Superadditivity alone gives a lower bound. Reversing every sign
and cancelling the two sums forces equality. The list determines
the parentheses throughout the proof.
-/
namespace Graviterra.GridMetric
open Replication RankForcing RankForcing.Table SignedOrbit SignedSelection
noncomputable section
variable {S : Rules} {ι : Type} (h : Output S) (u : ι ↪ ℕ)
local notation "G" => realized S

def linear (l : List ι) (x : ι → ℝ) :=
  iter (fun i => component h (u i) (x i)) l

lemma linear_cons (j : ι) (l : List ι) (x : ι → ℝ) :
    linear h u (j::l) x = plus (G) (component h (u j) (x j)) (linear h u l x) := rfl

lemma linear_zero (l : List ι) : linear h u l 0 = origin (G) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [linear_cons,Pi.zero_apply,component_pos _ _ le_rfl,scale_nonpos _ le_rfl,ih,plus_origin]

lemma linear_generated (l : List ι) (x : ι → ℝ) : Generated h (linear h u l x) := by
  induction l with
  | nil => exact .zero
  | cons j l ih => exact .add (component_generated h _ _) ih

lemma outside {i : ι} {l : List ι} (p : i ∉ l) (a : ℝ) (x : ι → ℝ) :
    cross (G) (component h (u i) a) (linear h u l x) = 0 := by
  induction l generalizing a with
  | nil => exact cross_origin _ _
  | cons j l ih =>
    obtain ⟨d,q⟩ := not_or.mp (mt List.mem_cons.mpr p)
    have z (b : ℝ) : 0 ≤ cross (G) (component h (u i) b) (linear h u (j :: l) x) := by
      rw [linear_cons]
      have e := cross_add (G) (component h (u i) b)
        (component h (u j) (x j)) (linear h u l x)
      rw [component_apart h (u.injective.ne d),ih q b,add_zero] at e
      exact e
    have e := opposite_bound (G) (component_opp h (u i) a) (linear h u (j::l) x)
    rw [cross_symm (G) _ (component h _ a),cross_symm (G) _ (component h _ (-a))] at e
    linarith only [e,z a,z (-a)]

lemma linear_opp {l : List ι} (p : l.Nodup) (x : ι → ℝ) :
    plus (G) (linear h u l x) (linear h u l (-x)) = origin (G) := by
  induction l with
  | nil => exact plus_origin _
  | cons j l ih =>
    obtain ⟨d,q⟩ := List.nodup_cons.mp p
    rw [linear_cons,linear_cons,Pi.neg_apply]
    exact orthogonal_opposite (G) (component_opp h _ _) (ih q)
      (outside h u d _ _) (outside h u d _ _) (outside h u d _ _) (outside h u d _ _)

variable [DecidableEq ι]

lemma linear_lower {l : List ι} (p : l.Nodup) (x y : ι → ℝ) :
    ∑ i ∈ l.toFinset, x i*y i ≤ cross (G) (linear h u l x) (linear h u l y) := by
  induction l with
  | nil => simp [linear,iter,cross_origin]
  | cons j l ih =>
    obtain ⟨d,q⟩ := List.nodup_cons.mp p
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using d),linear_cons,linear_cons]
    have e := cross4 (G) (component h (u j) (x j)) (linear h u l x)
      (component h (u j) (y j)) (linear h u l y)
    rw [component_moment,outside h u d,cross_symm (G) (linear h u l x) (component h _ _),
      outside h u d,add_zero,add_zero] at e
    exact (add_le_add (le_refl _) (ih q)).trans e

theorem linear_dot {l : List ι} (p : l.Nodup) (x y : ι → ℝ) :
    cross (G) (linear h u l x) (linear h u l y) = ∑ i ∈ l.toFinset, x i*y i := by
  have a := linear_lower h u p x (-y)
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib] at a
  linarith only [linear_lower h u p x y,a,opposite_bound (G) (linear_opp h u p y)
    (linear h u l x)]

theorem linear_sq {l : List ι} (p : l.Nodup) (x y : ι → ℝ) :
    sq (G) (linear h u l x) (linear h u l y) = ∑ i ∈ l.toFinset, (x i-y i)^2 := by
  rw [sq_expansion,← cross_self,← cross_self,linear_dot h u p,linear_dot h u p,
    linear_dot h u p,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [Fintype ι]

def standardFlat : CubeChart.Flat ι (cone (G)) where
  read := linear h u Finset.univ.toList
  zero := linear_zero h u _
  euclid x y := by
    simpa only [Finset.toList_toFinset] using
      linear_sq h u (Finset.nodup_toList (Finset.univ : Finset ι)) x y

#print axioms linear_generated
#print axioms outside
#print axioms linear_opp
#print axioms linear_dot
#print axioms linear_sq
#print axioms standardFlat
end
end Graviterra.GridMetric
