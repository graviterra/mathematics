import TetraStereo.Combinatorics.CopyGrid

/-! Replicate all generator occurrences in a rational term at once.
Different generators can have different fixed numbers of copies. -/
namespace Graviterra.CopyGrid
open RankForcing RankForcing.Table RankClauses Filter Topology
noncomputable section
variable {Λ : Type} {n : ℕ}

structure Plan (Λ : Type) where
  levels : Λ → ℚ
  rows : Λ → List (Axis Λ)

variable (P : Plan Λ)

def cells (m : ℕ) (l : Λ) := grid m (P.rows l) (P.levels l)

def replace (m : ℕ) : ∀ {n}, Term Λ n → Term Λ n
  | _, .gen l => cells P m l
  | _, .zero k => .zero k
  | _, .all k => .all k
  | _, .meet a b => .meet (replace m a) (replace m b)
  | _, .join a b => .join (replace m a) (replace m b)
  | _, .push t a => .push t (replace m a)
  | _, .pull t a => .pull t (replace m a)

def copies : ∀ {n}, Term Λ n → ℕ
  | _, .gen l => (P.rows l).length
  | _, .zero _ | _, .all _ => 0
  | _, .meet a b | _, .join a b => copies a + copies b
  | _, .push _ a | _, .pull _ a => copies a

def tests (a : Term Λ n) (m : ℕ) : Set (Clause Λ) :=
  near (replace P m a) a (m*m) (m*m) (copies P a * (1+m))

variable (R : Term.Rules Λ Term.Valid)
local notation "T" => Term.universal R

def substitute (a : Term Λ n) : (T).Seq n :=
  (T).seqTable.run (fun l => normalized R (P.rows l) (P.levels l)) a

theorem stage (a : Term Λ n) (i : ℕ) :
    (substitute P R a).val i = replace P i.factorial a := by
  induction a with
  | all | zero | gen => rfl
  | meet a b ha hb => exact congrArg₂ Term.meet ha hb
  | join a b ha hb => exact congrArg₂ Term.join ha hb
  | push t a ha => exact congrArg (Term.push t) ha
  | pull t a ha => exact congrArg (Term.pull t) ha

theorem rate (a : Term Λ n) (m : ℕ) (hm : 0 < m) (h : ∀ d ∈ tests P a m, ok R d) :
    |R.r (replace P m a) - R.r a| ≤ copies P a / (m:ℝ)^2 + copies P a / (m:ℝ) := by
  have g := readNear (a := replace P m a) (b := a) (u := m*m) (v := m*m)
    (w := copies P a * (1+m)) h
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at g
  push_cast at g
  apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ)^2 by positivity)).mp
  rw [show (m:ℝ)^2 * (copies P a / (m:ℝ)^2 + copies P a / (m:ℝ)) =
    copies P a * (1 + (m:ℝ)) by field_simp,pow_two]
  exact g

/-- Exact replication in the completed geometry, for all arities. -/
theorem replicate (a : Term Λ n) (h : ∀ m : ℕ, 0 < m → ∀ d ∈ tests P a m, ok R d) :
    (T).seqTable.r (substitute P R a) = R.r a := by
  have s := tendsto_const_div_atTop_nhds_zero_nat (copies P a : ℝ)
  have lim : Tendsto (fun m : ℕ => copies P a / (m:ℝ)^2 + copies P a / (m:ℝ))
      atTop (𝓝 0) := by
    simpa only [add_zero,zero_mul,div_mul_div_comm,mul_one,pow_two] using
      ((s.mul (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))).add s)
  have conv : Tendsto (fun m => R.r (replace P m a)) atTop (𝓝 (R.r a)) := by
    refine Metric.tendsto_nhds.mpr fun ε pos => ?_
    filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds pos)] with m hm he
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (rate P R a m hm (h m hm)) he
  have grows : Tendsto Nat.factorial atTop atTop :=
    tendsto_atTop_mono (fun i => i.self_le_factorial) tendsto_id
  apply tendsto_nhds_unique_of_eventuallyEq ((T).limR_spec (substitute P R a))
    (conv.comp grows)
  exact Eventually.of_forall fun i => congrArg R.r (stage P R a i)

#print axioms stage
#print axioms rate
#print axioms replicate
end
end Graviterra.CopyGrid
