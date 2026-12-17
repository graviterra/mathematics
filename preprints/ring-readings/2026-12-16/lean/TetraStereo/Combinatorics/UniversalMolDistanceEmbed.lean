import TetraStereo.Combinatorics.UniversalMolDistanceHand
import TetraStereo.Combinatorics.UniversalMolDistanceRank

/-! # Polynomial feasibility in a prescribed dimension using distances alone

The distance array may contain arbitrary expressions sharing any variables.
The Gram recurrence forces symmetry as well as the rank and positivity
conditions. A separate hollow-diagonal test is essential. In particular
a table is never assumed symmetric, metric or even nonnegative.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic
open Universal HexagonStrip
open scoped InnerProductSpace
variable {I α : Type}

def zeroTest (xs : List I) (G : I → I → Expr α) : Formula α :=
  .all xs fun i => .all xs fun j => .eq (G i j) 0

def nextGram (G : I → I → Expr α) (i a b : I) :=
  G i i * G a b - G i a * G i b

def gramTest (xs : List I) : ℕ → (I → I → Expr α) → Formula α
  | 0,G => zeroTest xs G
  | n+1,G => .or (zeroTest xs G) (.any xs fun i =>
      .and (.lt 0 (G i i)) (gramTest xs n (nextGram G i)))

noncomputable def values (G : I → I → Expr α) (ρ : α → ℝ) := fun i j => (G i j).eval ρ

theorem gramTest_iff (xs : List I) (full : ∀ i, i ∈ xs) (ρ : α → ℝ) (n : ℕ)
    (G : I → I → Expr α) : (gramTest xs n G).Holds ρ ↔ RankOK (values G ρ) n := by
  induction n generalizing G with
  | zero => simp [gramTest,zeroTest,rank_zero,values,full]
  | succ n ih =>
    have eq (i : I) : values (nextGram G i) ρ = peel (values G ρ) i := rfl
    simp only [gramTest,Formula.Holds,Formula.holds_any,ih,eq,rank_succ,
      zeroTest,Formula.holds_all,full,true_and,true_implies,Expr.eval_ofNat,Nat.cast_zero]
    rfl

def originGram (D : I → I → Expr α) (o i j : I) : Expr α :=
  (D i o + D j o - D i j) * .rat (1/2)

def embed (D : I → I → Expr α) (xs : List I) (n : ℕ) : Formula α :=
  match xs with
  | [] => .top
  | o::_ => .and (.all xs fun i => .eq (D i i) 0) (gramTest xs n (originGram D o))

noncomputable def gramAt (D : I → I → ℝ) (o i j : I) := (D i o + D j o - D i j)/2

theorem origin_eq (D : I → I → Expr α) (ρ : α → ℝ) (o : I) :
    values (originGram D o) ρ = gramAt (values D ρ) o := by
  funext i j
  simp [values,originGram,gramAt]
  ring

theorem distance_iff (D : I → I → ℝ) (o : I) (n : ℕ) :
    ((∀ i, D i i = 0) ∧ RankOK (gramAt D o) n) ↔
    ∃ p : I → EuclideanSpace ℝ (Fin n), ∀ i j, D i j = ‖p i-p j‖^2 := by
  rw [rank_exact]
  constructor
  · rintro ⟨z,p,eq⟩
    refine ⟨p,fun i j => ?_⟩
    rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      eq,eq,eq]
    simp only [gramAt,z]
    ring
  rintro ⟨p,h⟩
  refine ⟨fun i => by simp [h],fun i => p i - p o,fun i j => ?_⟩
  rw [gramAt,h,h,h,show p i - p j = p i - p o - (p j - p o) by abel]
  rw [norm_sub_sq_real (p i-p o) (p j-p o)]
  ring

theorem embed_iff (D : I → I → Expr α) (xs : List I) (full : ∀ i, i ∈ xs)
    (n : ℕ) (ρ : α → ℝ) : (embed D xs n).Holds ρ ↔
    ∃ p : I → EuclideanSpace ℝ (Fin n), ∀ i j, (D i j).eval ρ = ‖p i-p j‖^2 := by
  cases xs with
  | nil => exact iff_of_true trivial ⟨0,fun i => (List.not_mem_nil (full i)).elim⟩
  | cons o xs =>
    rw [embed,Formula.Holds,gramTest_iff _ full,origin_eq]
    apply Iff.trans _ (distance_iff (values D ρ) o n)
    simp only [Formula.holds_all,full,true_implies,Formula.Holds,Expr.eval_ofNat,Nat.cast_zero]
    rfl

variable [DecidableEq I]

def distinctTest (D : I → I → Expr α) (xs : List I) : Formula α :=
  .all xs fun i => .all xs fun j => if i = j then .top else .lt 0 (D i j)

theorem distinctTest_iff {D : I → I → Expr α} {ρ : α → ℝ} {p : I → V}
    (h : TableOf D ρ p) (xs : List I) (full : ∀ i, i ∈ xs) :
    (distinctTest D xs).Holds ρ ↔ Function.Injective p := by
  simp only [distinctTest,Formula.holds_all,full,true_implies]
  constructor
  · intro all i j eq
    by_contra ne
    have bad := all i j
    simp [ne,h i j,eq] at bad
  intro inj i j
  split
  · trivial
  next ne =>
    rw [Formula.Holds,h i j,Expr.eval_ofNat,Nat.cast_zero]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ne)))

assert_kernel_only gramTest_iff
assert_kernel_only distance_iff
assert_kernel_only embed_iff
assert_kernel_only distinctTest_iff
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic
