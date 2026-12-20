import TetraStereo.Combinatorics.RankClauses
import TetraStereo.Combinatorics.TermContinuity
import TetraStereo.Combinatorics.GateLimit

/-! Arbitrary copy counts. At every leaf take the entire rectangle
before forming joins. This needs no distributivity assumption. -/
namespace Graviterra.CopyGrid
open RankForcing RankForcing.Table RankClauses Filter Topology
variable {Λ : Type} {n : ℕ}

def pass (q : ℕ) (p s : ℚ) : Bool :=
  if 0 ≤ p then decide (0 ≤ s ∧ q*p^2 ≤ s^2)
  else decide (0 ≤ s ∨ s^2 ≤ q*p^2)

theorem pass_iff (q : ℕ) (p s : ℚ) :
    pass q p s = true ↔ Real.sqrt q * p ≤ (s:ℝ) := by
  have sq : (Real.sqrt q * (p:ℝ))^2 = q*(p:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
  by_cases hp : 0 ≤ p
  · rw [pass,if_pos hp,decide_eq_true_eq]
    have ph : 0 ≤ Real.sqrt q * (p:ℝ) := mul_nonneg (Real.sqrt_nonneg _) (by exact_mod_cast hp)
    by_cases hs : 0 ≤ s
    · rw [and_iff_right hs,← sq_le_sq₀ ph (by exact_mod_cast hs : 0 ≤ (s:ℝ)),sq]
      norm_cast
    · have e : (s:ℝ) < 0 := by exact_mod_cast lt_of_not_ge hs
      simp [hs,not_le.mpr (e.trans_le ph)]
  · rw [pass,if_neg hp,decide_eq_true_eq]
    have ph : Real.sqrt q * (p:ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (by exact_mod_cast (lt_of_not_ge hp).le)
    by_cases hs : 0 ≤ s
    · exact iff_of_true (.inl hs) (ph.trans (by exact_mod_cast hs))
    · have e : (s:ℝ) < 0 := by exact_mod_cast lt_of_not_ge hs
      have g := sq_le_sq₀ (neg_nonneg.mpr e.le) (neg_nonneg.mpr ph)
      rw [neg_sq,neg_sq,neg_le_neg_iff,sq] at g
      rw [or_iff_right hs,← g]
      norm_cast

abbrev Axis (Λ : Type) := ℚ → Term Λ 1

def walk (m : ℕ) (g : ℚ → Bool) : List (Axis Λ) → ℚ → Term Λ 1 → Term Λ 1
  | [], s, a => if g s then a else .zero 1
  | x::xs, s, a => meshJoin (fun i =>
      let b := (i:ℚ)/m
      walk m g xs (s+b) (.meet a (x b))) (meshIndices m)

def grid (m : ℕ) (l : List (Axis Λ)) (p : ℚ) :=
  walk m (pass l.length p) l 0 (.all 1)

lemma meshLe (X : Term.Test Λ) (f : ℤ → Term Λ 1) (is : List ℤ)
    (z : RationalPoints.Rel X.V 1) :
    Term.eval X (meshJoin f is) ≤ z ↔ ∀ i ∈ is, Term.eval X (f i) ≤ z := by
  induction is with
  | nil => simp [meshJoin,Term.eval]
  | cons i is ih => simp [meshJoin,Term.eval,sup_le_iff,ih]

lemma walks {m n : ℕ} (hn : 0 < n) (h : m ∣ n) (g : ℚ → Bool) (l : List (Axis Λ))
    (s : ℚ) (a : Term Λ 1) :
    Term.Valid (walk m g l s a) (walk n g l s a) := by
  intro X
  induction l generalizing s a with
  | nil => simp [walk]
  | cons x xs ih =>
    rw [walk,walk,meshLe]
    intro i hi
    obtain ⟨j,hj,copy⟩ := GateLimit.liftIndex hn h hi
    refine le_trans (ih (s + (i:ℚ)/m) (.meet a (x ((i:ℚ)/m)))) ?_
    have mem := (meshLe X (fun j => walk n g xs (s + (j:ℚ)/n)
      (.meet a (x ((j:ℚ)/n)))) (meshIndices n) _).mp le_rfl j hj
    rw [copy] at mem
    exact mem

lemma grid_mono (l : List (Axis Λ)) (p : ℚ) (i j : ℕ) (le : i ≤ j) :
    Term.Valid (grid i.factorial l p) (grid j.factorial l p) :=
  walks (Nat.factorial_pos j) (Nat.factorial_dvd_factorial le) _ _ _ _

noncomputable section
variable (R : Term.Rules Λ Term.Valid)
local notation "T" => Term.universal R

theorem stable (f : ℕ → Term Λ n)
    (h : ∀ i j, i ≤ j → Term.Valid (f i) (f j)) : (T).Stable f := by
  have mono : Monotone (fun i => R.r (f i)) := fun i j hij => R.mono (h i j hij)
  have upper : BddAbove (Set.range fun i => R.r (f i)) :=
    ⟨R.r (.all n),by rintro _ ⟨i,rfl⟩; exact R.mono fun X => by simp [Term.eval]⟩
  have cv := (tendsto_atTop_ciSup mono upper).cauchySeq
  have dist (i j : ℕ) (le : i ≤ j) :
      (T).d (f i) (f j) = R.r (f j) - R.r (f i) := by
    have raw : (T).raw (f i) ≤ (T).raw (f j) := h i j le _
    have eq : (T).r ((T).meet (f j) (f i)) = (T).r (f i) :=
      (T).congr (by rw [(T).rawMeet,inf_eq_right.mpr raw])
    rw [d,(T).zeroOfLe raw,zero_add,loss,eq]
    rfl
  intro ε he
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp cv ε he
  refine ⟨k,fun i hi j hj => ?_⟩
  rcases le_total i j with l|l
  · rw [dist i j l]
    exact lt_of_le_of_lt (le_abs_self _) (by rw [← Real.dist_eq]; exact hk j hj i hi)
  · rw [(T).dSym,dist j i l]
    exact lt_of_le_of_lt (le_abs_self _) (by rw [← Real.dist_eq]; exact hk i hi j hj)

def normalized (l : List (Axis Λ)) (p : ℚ) : (T).Seq 1 :=
  ⟨fun i => grid i.factorial l p,stable R _ (grid_mono l p)⟩

#print axioms pass_iff
#print axioms grid_mono
#print axioms stable
#print axioms normalized
end
end Graviterra.CopyGrid
