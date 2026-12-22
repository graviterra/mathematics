import TetraStereo.Gaussian.MatrixCutsAction

/-!
# Graviterra — normalized matrix lengths are unchanged on all suffixes

Use the logarithm of the cardinality of the image over the finite
residue ring. This counts partial powers of two in the image.
Both the ambient size and image size acquire the same exponent
on repetition.
-/

noncomputable section
namespace Graviterra.MatrixCuts
open Shear Hat Function

theorem size_conjugate {V W : Type} [AddCommGroup V] [AddCommGroup W]
    (e : V ≃ W) (A : AddMonoid.End V) (B : AddMonoid.End W)
    (h : ∀ x, e (A x) = B (e x)) : size V A.range = size W B.range := by
  let f : A.range → B.range := fun x => ⟨e x.val, by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨e y, (h y).symm.trans (congrArg e hy)⟩⟩
  have bij : Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (e.injective (congrArg Subtype.val hxy))
    rintro ⟨_,y,rfl⟩
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨⟨_, x, rfl⟩, Subtype.ext (h x)⟩
  unfold size
  rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_congr e]

theorem size_repeated {V : Type} [AddCommGroup V]
    (I : Type) [Finite I] [Nonempty I] (A : AddMonoid.End V) :
    size (I → V) (repeatFrame I A).range = size V A.range := by
  let f : (repeatFrame I A).range → (I → A.range) := fun x i => ⟨x.val i, by
    obtain ⟨y,hy⟩ := x.property
    exact ⟨y i, congrFun hy i⟩⟩
  have bij : Bijective f := by
    constructor
    · intro x y hxy
      exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun hxy i))
    intro z
    have pre (i : I) : ∃ x, A x = (z i).val := (z i).property
    choose x hx using pre
    exact ⟨⟨_, x, rfl⟩, funext fun i => Subtype.ext (hx i)⟩
  unfold size
  rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fun, Nat.card_fun,
    Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow,
    mul_div_mul_left _ _ (by exact_mod_cast (Nat.card_pos (α := I)).ne')]

variable {N m : ℕ}

def pack (N m : ℕ) : Stage N (N+m) ≃ (Word m → Coords N N) :=
  let shape := (Equiv.prodComm (Word m) (Word N)).trans (Fin.appendEquiv N m)
  (Equiv.ofBijective _ (read_bijective N (N+m))).trans
    ((Equiv.arrowCongr shape.symm (Equiv.refl (R N))).trans (Equiv.curry _ _ _))

def rows (M : Square N) : AddMonoid.End (Coords N N) where
  toFun := M.mulVec
  map_zero' := Matrix.mulVec_zero _
  map_add' := Matrix.mulVec_add _

theorem packed (h : N ≤ N+m) (M : Square N) (x : Stage N (N+m)) :
    pack N m (stageAction h M x) = repeatFrame (Word m) (rows M) (pack N m x) := by
  funext t p
  change read N (N+m) (stageMap h M x) (Fin.append p t) =
    ∑ q, M p q * read N (N+m) x (Fin.append q t)
  have fst : front h (Fin.append p t) = p := funext (Fin.append_left' p t)
  rw [stage_apply, fst]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [put_append]

theorem matrix_length (h : N ≤ m) (M : Square N) :
    size (Stage N m) (stageAction h M).range = size (Coords N N) (rows M).range := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (size_conjugate (pack N k) _ _ (packed h M)).trans (size_repeated _ _)

#print axioms size_conjugate
#print axioms size_repeated
#print axioms matrix_length

end Graviterra.MatrixCuts
