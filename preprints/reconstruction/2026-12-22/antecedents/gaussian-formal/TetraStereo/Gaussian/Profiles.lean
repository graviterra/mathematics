import TetraStereo.Gaussian.Rays
import TetraStereo.Gaussian.Heights

/-! A directed comparison as a restriction of the convex index of two
translated lattices. This uses the same exchange theorem as global height. -/
noncomputable section
namespace Gaussian.Profiles
open Rays Heights
variable {M : Type*} [Lattice M] (v : Index M)

structure Shift where
  act : ℝ → M → M
  zero : ∀ A, act 0 A = A
  add : ∀ x y A, act (x+y) A = act x (act y A)
  sup : ∀ x A B, act x (A ⊔ B) = act x A ⊔ act x B
  idx : ∀ x A, v.val (act x A) = v.val A + x

variable {v} (S : Shift v)
def joinAt (A B : M) (x : Bool → ℝ) : M := S.act (x false) A ⊔ S.act (x true) B
def cost (A B : M) (x : Bool → ℝ) := v.val (joinAt S A B x)
def compareAt (A B : M) (s : ℝ) := inc v A (S.act s B)

variable {S} {A B : M}

lemma chain_max (h : Monotone fun t => S.act t A) (x y : ℝ) :
    S.act (max x y) A = S.act x A ⊔ S.act y A := by
  rcases le_total x y with hx|hy
  · rw [max_eq_right hx, sup_eq_right.mpr (h hx)]
  · rw [max_eq_left hy, sup_eq_left.mpr (h hy)]

theorem convex_index (ha : Monotone fun t => S.act t A) (hb : Monotone fun t => S.act t B) :
    ConvexOn ℝ Set.univ (cost S A B) := by
  have mono : Monotone (joinAt S A B) := fun _ _ h => sup_le_sup (ha (h _)) (hb (h _))
  apply convex_of_exchange (f := cost S A B) (v.mono.comp mono)
  · intro x y
    have he : joinAt S A B (x ⊔ y) = joinAt S A B x ⊔ joinAt S A B y := by
      unfold joinAt
      simp only [Pi.sup_apply, chain_max ha, chain_max hb]
      ac_rfl
    have hle : joinAt S A B (x ⊓ y) ≤ joinAt S A B x ⊓ joinAt S A B y :=
      le_inf (mono inf_le_left) (mono inf_le_right)
    unfold cost
    rw [he]
    exact (add_le_add le_rfl (v.mono hle)).trans_eq (v.modular _ _)
  · intro x y c
    have translation (z : Bool → ℝ) :
        cost S A B (fun i => z i + c) = cost S A B z + c := by
      unfold cost joinAt
      dsimp only
      rw [add_comm (z false), add_comm (z true), S.add, S.add, ← S.sup, S.idx]
    rw [translation, translation]
    ring


theorem convex_profile (ha : Monotone fun t => S.act t A)
    (hb : Monotone fun t => S.act t B) :
    ConvexOn ℝ Set.univ (compareAt S A B) := by
  let line : ℝ → Bool → ℝ := fun s j => if j then s else 0
  have eqn (s : ℝ) : compareAt S A B s = cost S A B (line s) - (v.val B + s) := by
    simp [line, cost, joinAt, compareAt, inc, S.zero, S.idx]
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha' hb' hab
  have hc := (convex_index ha hb).2 (Set.mem_univ (line x)) (Set.mem_univ (line y)) ha' hb' hab
  have add : a • line x + b • line y = line (a*x+b*y) := by
    funext j
    cases j <;> simp [line]
  rw [add, smul_eq_mul, smul_eq_mul] at hc
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, eqn, eqn x, eqn y]
  linarith [congrArg (fun z => z * v.val B) hab]

theorem bounds (A : M) (hb : Monotone fun t => S.act t B) {s t : ℝ} (hst : s ≤ t) :
    0 ≤ compareAt S A B s - compareAt S A B t ∧
    compareAt S A B s - compareAt S A B t ≤ t - s := by
  refine ⟨sub_nonneg.mpr (inc_anti v A (hb hst)), ?_⟩
  unfold compareAt inc
  rw [S.idx, S.idx]
  linarith [v.mono (sup_le_sup_left (hb hst) A)]

theorem reversal (S : Shift v) (A B : M) (s : ℝ) :
    compareAt S A B s = v.val A - v.val B - s + compareAt S B A (-s) := by
  have e := S.idx s (B ⊔ S.act (-s) A)
  rw [S.sup, ← S.add, add_neg_cancel, S.zero, sup_comm] at e
  unfold compareAt inc
  rw [S.idx, S.idx]
  linarith

#print axioms convex_profile
#print axioms bounds
#print axioms reversal
end Gaussian.Profiles
