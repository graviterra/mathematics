import TetraStereo.Combinatorics.GridStandard

/-! # Reading a flat by disjoint rows in any prescribed order -/
namespace Graviterra.Bundle
open GridMetric RankForcing RankForcing.Table SignedSelection
noncomputable section
variable {S : Rules} (h : Output S) {ι J : Type} [DecidableEq J] [Fintype J] (u : J ↪ ℕ)
local notation "G" => realized S

omit [Fintype J] in
private lemma spot_list (i : J) (r : ℝ) (l : List J) (p : l.Nodup) :
    linear h u l (fun j => if j = i then r else 0) =
      if i ∈ l then component h (u i) r else origin (G) := by
  induction l with
  | nil => simp [linear,iter]
  | cons j l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp p
    rw [linear_cons,ih b]
    by_cases e : j = i
    · subst j
      rw [if_pos rfl,if_neg a,plus_origin,if_pos List.mem_cons_self]
    rw [if_neg e,component_pos _ _ le_rfl,scale_nonpos _ le_rfl,origin_plus]
    simp only [List.mem_cons,Ne.symm e,false_or]

lemma spot (i : J) (r : ℝ) :
    (standardFlat h u).read (fun j => if j = i then r else 0) = component h (u i) r := by
  simpa using spot_list h u i r Finset.univ.toList Finset.univ.nodup_toList

lemma rows [DecidableEq ι] (x : ι → J → ℝ) {l : List ι} (p : l.Nodup) :
    (standardFlat h u).read (∑ i ∈ l.toFinset, x i) =
      iter (fun i => (standardFlat h u).read (x i)) l := by
  induction l with
  | nil => simp [iter,(standardFlat h u).zero]; rfl
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp p
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using a),
      (standardFlat h u).add,coneSum,ih b,iter]

def put [Fintype ι] (f : ι ↪ J) (x : ι → ℝ) : J → ℝ :=
  ∑ i, fun j => if j = f i then x i else 0

theorem fragment [DecidableEq ι] [Fintype ι] (f : ι ↪ J) (x : ι → ℝ) :
    (standardFlat h u).read (put f x) = (standardFlat h (f.trans u)).read x := by
  have a := rows h u (fun i j => if j = f i then x i else 0) Finset.univ.nodup_toList
  simp only [Finset.toList_toFinset,spot] at a
  exact a

#print axioms spot
#print axioms rows
#print axioms fragment
end
end Graviterra.Bundle
