import TetraStereo.Gaussian.MatrixCutsBasis

/-!
# Graviterra — arbitrary prefix matrices preserve zero slices

Allow every matrix on the first N slots, including singular matrices.
All rows act independently of the suffix. Partial selections on words
are a special case.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear

variable {N m : ℕ} {A : AddMonoid.End (Stage N (N+m))}

def put {N m : ℕ} (p : Word N) (w : Word m) : Word m :=
  fun j => if hj : j.val < N then p ⟨j.val,hj⟩ else w j

theorem put_append (q p : Word N) (t : Word m) :
    put q (Fin.append p t) = Fin.append q t := by
  unfold put
  refine funext (Fin.addCases (fun i => ?_) (fun i => ?_))
  · rw [dif_pos (show (Fin.castAdd m i).val < N from i.isLt), Fin.append_left]
    rfl
  · rw [dif_neg (show ¬(Fin.natAdd N i).val < N by simp),
      Fin.append_right, Fin.append_right]

def MatrixAt {N m : ℕ} (h : N ≤ m) (T : AddMonoid.End (Stage N m)) : Prop :=
  ∃ M : Word N → Word N → R N, ∀ (x : Stage N m) (w : Word m),
    read N m (T x) w = ∑ q, M (fun i => w (Fin.castLE h i)) q *
      read N m x (fun j => if hj : j.val < N then q ⟨j.val,hj⟩ else w j)

theorem FirstAt.matrix {N m : ℕ} {T : AddMonoid.End (Stage N m)} {h : N ≤ m}
    (a : FirstAt h T) : MatrixAt h T := by
  classical
  obtain ⟨g, e⟩ := a
  refine ⟨fun p q => if g p = some q then 1 else 0, ?_⟩
  intro x w
  rw [e]
  cases hg : g (fun i => w (Fin.castLE h i)) <;> simp [hg, ite_mul]

def Block (A : AddMonoid.End (Stage N (N+m))) : Prop :=
  ∃ M : Word N → Word N → R N, ∀ x (p : Word N) (t : Word m),
    read N (N+m) (A x) (Fin.append p t) =
      ∑ q, M p q * read N (N+m) x (Fin.append q t)

theorem MatrixAt.block {h : N ≤ N+m} (a : MatrixAt h A) : Block A := by
  obtain ⟨M, e⟩ := a
  refine ⟨M, ?_⟩
  intro x p t
  have fst : (fun i => Fin.append p t (Fin.castLE h i)) = p :=
    funext (Fin.append_left' p t)
  rw [e, fst]
  exact Finset.sum_congr rfl fun q _ =>
    congrArg (fun w => M p q * read N (N+m) x w) (put_append q p t)

theorem Block.zero (a : Block A) (F : Frame N) (x : Stage N (N+m)) (t : Word m)
    (hx : slice F x t = 0) : slice F (A x) t = 0 := by
  obtain ⟨M,e⟩ := a
  funext p
  have h : slice F (A x) t p = ∑ q, M p q * slice F x t q := by
    simp only [slice, run_apply, e, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [h, hx]
  simp

#print axioms FirstAt.matrix
#print axioms MatrixAt.block
#print axioms Block.zero

end Graviterra.MatrixCuts
