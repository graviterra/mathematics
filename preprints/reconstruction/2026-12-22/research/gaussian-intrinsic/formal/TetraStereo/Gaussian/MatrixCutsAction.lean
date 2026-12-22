import TetraStereo.Gaussian.MatrixCutsSlices

/-!
# Graviterra — the prefix matrix action on a tensor stage

All square matrices of order 8^N over ℤ/(2^N) act by one and the
same formula on each suffix. The stage action is a unital ring
homomorphism. No choice of basis or bound on its rank is needed.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear

abbrev Square (N : ℕ) := Matrix (Word N) (Word N) (R N)

variable {N m : ℕ} (h : N ≤ m)

def front (w : Word m) : Word N := fun i => w (Fin.castLE h i)

@[simp] lemma front_put (p : Word N) (w : Word m) : front h (put p w) = p := by
  funext i
  unfold front put
  rw [dif_pos (show (Fin.castLE h i).val < N from i.isLt)]
  rfl

@[simp] lemma put_front (w : Word m) : put (front h w) w = w := by
  funext i
  unfold put
  split <;> rfl

@[simp] lemma put_put (p q : Word N) (w : Word m) : put p (put q w) = put p w := by
  funext i
  unfold put
  split <;> rfl

def wordAction (M : Square N) : AddMonoid.End (Coords N m) where
  toFun v w := ∑ q, M (front h w) q * v (put q w)
  map_zero' := by funext w; simp
  map_add' v z := by funext w; simp [mul_add, Finset.sum_add_distrib]

def stageMap (M : Square N) : AddMonoid.End (Stage N m) :=
  let e := AddEquiv.ofBijective (read N m) (read_bijective N m)
  e.symm.toAddMonoidHom.comp ((wordAction h M).comp e.toAddMonoidHom)

theorem stage_apply (M : Square N) (x : Stage N m) (w : Word m) :
    read N m (stageMap h M x) w = ∑ q, M (front h w) q * read N m x (put q w) := by
  let e := AddEquiv.ofBijective (read N m) (read_bijective N m)
  exact congrFun (e.apply_symm_apply (wordAction h M (e x))) w

def stageAction : Square N →+* AddMonoid.End (Stage N m) where
  toFun := stageMap h
  map_zero' := by
    apply AddMonoidHom.ext
    intro x
    apply read_injective
    funext w
    change read N m (stageMap h 0 x) w = read N m 0 w
    simp [stage_apply]
  map_one' := by
    apply AddMonoidHom.ext
    intro x
    apply read_injective
    funext w
    change read N m (stageMap h 1 x) w = read N m x w
    simp [stage_apply, Matrix.one_apply, ite_mul]
  map_add' M L := by
    apply AddMonoidHom.ext
    intro x
    apply read_injective
    funext w
    change read N m (stageMap h (M+L) x) w =
      read N m (stageMap h M x + stageMap h L x) w
    simp [stage_apply, add_mul, Finset.sum_add_distrib]
  map_mul' M L := by
    apply AddMonoidHom.ext
    intro x
    apply read_injective
    funext w
    change read N m (stageMap h (M*L) x) w = read N m (stageMap h M (stageMap h L x)) w
    simp only [stage_apply, Matrix.mul_apply, front_put, put_put, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]

theorem stage_matrix (M : Square N) : MatrixAt h (stageAction h M) :=
  ⟨M, stage_apply h M⟩

theorem stage_injective : Function.Injective (stageAction h) := by
  intro M L he
  ext p q
  classical
  obtain ⟨x,hx⟩ := (read_bijective N m).2 (fun w => if front h w = q then 1 else 0)
  let z : Word m := fun _ => (false,false,false)
  have e := congrArg (fun A : AddMonoid.End (Stage N m) => read N m (A x) (put p z)) he
  change read N m (stageMap h M x) (put p z) = read N m (stageMap h L x) (put p z) at e
  simpa [stage_apply, hx, mul_ite] using e

#print axioms stage_matrix
#print axioms stage_injective

end Graviterra.MatrixCuts
