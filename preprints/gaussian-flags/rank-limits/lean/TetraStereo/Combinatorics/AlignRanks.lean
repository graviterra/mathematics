import TetraStereo.Combinatorics.AlignRules
import TetraStereo.Combinatorics.AlphabetFlag

/-! # Ordinary convergence via adjacent placements

The placements can depend on the rational matrix term. Their bit supports
need not stabilize. Only its used columns must satisfy eventual geometric
estimates, each with its own constant and starting index.
-/
namespace Graviterra.GridMetric
open Filter RankForcing RankForcing.Table SignedSelection AlphabetPlacement Alphabet
open scoped Topology
noncomputable section
variable {Λ : Type} {n : ℕ}

/-- The generator hypotheses are imposed only at leaves of this term. -/
def OnLeaves (P : Λ → Prop) (a : Term Λ n) : Prop :=
  BlockProgram.onBlock (fun _ i => P i) ∅ a

theorem onLeaves_of_all {P : Λ → Prop} (p : ∀ i, P i) (a : Term Λ n) : OnLeaves P a := by
  induction a with
  | zero | all => trivial
  | gen i => exact p i
  | meet _ _ l r | join _ _ l r => exact ⟨l,r⟩
  | push _ _ u | pull _ _ u => exact u

theorem cost_geometric (e : ℕ → Λ → ℝ) (a : Term Λ n)
    (h : OnLeaves (fun i => ∃ C : ℝ, ∀ᶠ k in atTop, e k i ≤ C * rate^k) a) :
    ∃ C : ℝ, ∀ᶠ k in atTop, Table.cost (e k) a ≤ C * rate^k := by
  induction a with
  | zero | all => exact ⟨0,Eventually.of_forall fun _ => (zero_mul _).ge⟩
  | gen i => exact h
  | meet _ _ l r | join _ _ l r =>
    obtain ⟨A,p⟩ := l h.1
    obtain ⟨B,q⟩ := r h.2
    exact ⟨A+B,(p.and q).mono fun _ v => (add_le_add v.1 v.2).trans_eq (add_mul _ _ _).symm⟩
  | push _ _ u | pull _ _ u => exact u h

/-- No estimate on the initial segment is required. -/
theorem geometric_tail (x : ℕ → ℝ) (C : ℝ)
    (h : ∀ᶠ k in atTop, dist (x k) (x (k+1)) ≤ C * rate^k) :
    ∃ r, Tendsto x atTop (𝓝 r) ∧
      ∀ᶠ k in atTop, dist (x k) r ≤ C * rate^k / (1-rate) := by
  obtain ⟨N,p⟩ := eventually_atTop.mp h
  let y := fun i => x (i+N)
  have step (i : ℕ) : dist (y i) (y (i+1)) ≤ C * rate^N * rate^i := by
    unfold y
    rw [Nat.add_right_comm, mul_assoc, ← pow_add, Nat.add_comm N]
    exact p _ (Nat.le_add_left _ _)
  obtain ⟨r,l⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ rate_lt step)
  refine ⟨r,(tendsto_add_atTop_iff_nat N).mp l,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro k hk
  have b := dist_le_of_le_geometric_of_tendsto _ _ rate_lt step l (k-N)
  unfold y at b
  rwa [Nat.sub_add_cancel hk,mul_assoc,← pow_add,Nat.add_sub_of_le hk] at b

variable (S : Rules) (R : ℕ → Term.Rules Λ Term.Valid)
  (F G : ℕ → Λ → Flag (termRank S)) (t : Λ → ℝ)

/-- Both sides of an adjacent pair must represent the specified term.
The second realization at step k and the first at step k+1 may be different. -/
def AlignedAt (a : Term Λ n) : Prop :=
  ∀ᶠ k in atTop, (R k).r a = (cutRules S (F k) t).r a ∧
    (R (k+1)).r a = (cutRules S (G k) t).r a

def ColumnBound (i : Λ) : Prop :=
  ∃ C : ℝ, ∀ᶠ k in atTop, cutGap (F k i) (G k i) (t i) ≤ C * rate^k

theorem aligned_error (a : Term Λ n) (h : AlignedAt S R F G t a)
    (b : OnLeaves (ColumnBound S F G t) a) :
    ∃ r C : ℝ, Tendsto (fun k => (R k).r a) atTop (𝓝 r) ∧
      ∀ᶠ k in atTop, dist ((R k).r a) r ≤ C * rate^k / (1-rate) := by
  obtain ⟨C,p⟩ := cost_geometric (fun k i => cutGap (F k i) (G k i) (t i)) a b
  have z : ∀ᶠ k in atTop, dist ((R k).r a) ((R (k+1)).r a) ≤ C * rate^k := by
    filter_upwards [h,p] with k hk pk
    rw [hk.1,hk.2]
    exact (cut_budget S (F k) (G k) t a).trans pk
  obtain ⟨r,l,d⟩ := geometric_tail (fun k => (R k).r a) C z
  exact ⟨r,C,l,d⟩

theorem aligned_converges (a : Term Λ n) (h : AlignedAt S R F G t a)
    (b : ∀ i, ColumnBound S F G t i) :
    ∃ r : ℝ, Tendsto (fun k => (R k).r a) atTop (𝓝 r) := by
  obtain ⟨r,_,l,_⟩ := aligned_error S R F G t a h (onLeaves_of_all b a)
  exact ⟨r,l⟩

#print axioms onLeaves_of_all
#print axioms cost_geometric
#print axioms geometric_tail
#print axioms aligned_error
#print axioms aligned_converges
end
end Graviterra.GridMetric
