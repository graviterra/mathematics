import TetraStereo.Combinatorics.GridTriple

/-! The coordinates of the chart are the prescribed signed flags. -/
namespace Graviterra.GridMetric
open RankForcing RankForcing.Table SignedOrbit SignedSelection Replication
  CubePaths BorrowedBit
noncomputable section
variable {S : Rules} {ι : Type} [DecidableEq ι] (h : Output S) (u : ι ↪ ℕ)
local notation "G" => realized S

lemma origin_plus (A : Flag (termRank S)) : plus (G) (origin (G)) A = A :=
  (show plus (G) (origin (G)) A = plus (G) A (origin (G)) from
    Flag.ext fun _ => sumComm _ _ _).trans (plus_origin A)

lemma component_sign (i : ℕ) (s : Bool) :
    component h i (if s then 1 else -1) = wire h 1 i s := by
  have e (A : Flag (termRank S)) : scale (G) 1 A = A := by
    apply Flag.ext
    intro t
    rw [scaledCut _ _ one_pos,div_one]
  cases s
  · rw [if_neg (by decide), component_nonpos _ _ (by norm_num),neg_neg,e]
  rw [if_pos rfl,component_pos _ _ zero_le_one,e]

lemma linear_single (i : ι) (s : Bool) (l : List ι) (p : l.Nodup) :
    linear h u l (signed {i} s) = if i ∈ l then wire h 1 (u i) s else origin (G) := by
  induction l with
  | nil => simp [linear,iter]
  | cons j l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp p
    rw [linear_cons,ih b]
    by_cases e : j = i
    · subst j
      rw [if_neg a,plus_origin,if_pos List.mem_cons_self,
        show signed {i} s i = (if s then 1 else -1) by cases s <;> simp [signed,indicator],
        component_sign]
    rw [show signed {i} s j = 0 by cases s <;> simp [signed,indicator,e],
      component_pos _ _ le_rfl,scale_nonpos _ le_rfl,origin_plus]
    simp only [List.mem_cons,Ne.symm e,false_or]

variable [Fintype ι]

lemma flat_single (i : ι) (s : Bool) :
    (standardFlat h u).read (signed {i} s) = wire h 1 (u i) s := by
  simpa using linear_single h u i s Finset.univ.toList Finset.univ.nodup_toList

lemma flat_insert (i : ι) (s : Bool) {J : Finset ι} (a : i ∉ J) :
    (standardFlat h u).read (signed (insert i J) s) =
      plus (G) (wire h 1 (u i) s) ((standardFlat h u).read (signed J s)) := by
  have e : signed (insert i J) s = signed {i} s + signed J s := by
    funext j
    by_cases k : j = i
    · subst j; cases s <;> simp [signed,indicator,a]
    cases s <;> simp [signed,indicator,k]
  rw [e,(standardFlat h u).add,flat_single,coneSum]

def relabel (g : SignedOrbit.Perm) := GridMetric.act (R := S) ⟨rename g,h.action g⟩

lemma relabel_mul (g k : SignedOrbit.Perm) (A : Flag (termRank S)) :
    relabel h (g*k) A = relabel h g (relabel h k A) := by
  have eq : (⟨rename (g*k),h.action _⟩ : Term.rankPermutations S) =
      (⟨rename g,h.action _⟩ : Term.rankPermutations S) * ⟨rename k,h.action _⟩ :=
    Subtype.ext (rename_mul g k)
  unfold relabel
  rw [eq,act_mul]

lemma relabel_bit (g : SignedOrbit.Perm) {i j : ℕ} {s : Bool}
    (e : rename g (mark i s 0) = mark j s 0) :
    relabel h g (wire h 1 i s) = wire h 1 j s := by
  unfold relabel wire
  rw [rename_one,Equiv.Perm.one_apply,Equiv.Perm.one_apply,primitiveAct,e]

theorem flat_gate {a b t : ι} (ab : a ≠ b) (at' : a ≠ t) (bt : b ≠ t)
    (p : Equiv.Perm (Bits ι)) (ep : ∀ x, p x = BorrowedBit.gate [a,b] t x) (s : Bool) :
    relabel h (lifted u p) ((standardFlat h u).read (signed {a,b,t} s)) =
      (standardFlat h u).read (signed {a,b,t} s) := by
  obtain ⟨g,eq,sg⟩ := threeConjugate u ab at' bt p ep
  obtain ⟨da,db,dt⟩ := sg s
  have e : (standardFlat h u).read (signed {a,b,t} s) = relabel h g (total h s 1) := by
    rw [flat_insert h u a s (by simp [ab,at']),flat_insert h u b s (by simp [bt]),flat_single,
      ← relabel_bit h g da,← relabel_bit h g db,← relabel_bit h g dt]
    unfold total relabel
    rw [act_add,act_add]
  rw [e,← relabel_mul,eq,relabel_mul]
  exact congrArg (relabel h g) ((total_transport h s SignedOrbit.gate).trans (gate_full h s).symm)

#print axioms flat_single
#print axioms flat_insert
#print axioms relabel_mul
#print axioms relabel_bit
#print axioms flat_gate
end
end Graviterra.GridMetric
