import TetraStereo.Combinatorics.CubeAdapt

/-! # One independent digit between arbitrary uniform partitions

The radix is the exact ratio of the two cell sizes. A numbering is
chosen separately inside each coarse cell. No power-of-two assumption
or padding is involved.
-/
namespace Graviterra.ChainFactor
open CubeAdapt
noncomputable section
variable {α : Type} [Finite α] {R S : Setoid α}

def size (R : Setoid α) (a : α) := Nat.card {z // R.r z a}

lemma size_pos (R : Setoid α) (a : α) : 0 < size R a :=
  Nat.card_pos_iff.mpr ⟨⟨⟨a,R.refl a⟩⟩,inferInstance⟩

lemma ratio (sub : R ≤ S) (u : Uniform R) (a : α) (q : Quotient R) :
    size S q.out = size (down R S) q * size R a := by
  unfold size
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine (Equiv.subtypeEquiv (split u a) ?_).trans Equiv.prodSubtypeFstEquivSubtypeProd
  intro x
  change S.r x q.out ↔ (down R S).r (Quotient.mk R x) q
  simpa only [Quotient.out_eq] using (down_mk sub x q.out).symm

lemma quotient_uniform (sub : R ≤ S) (u : Uniform R) (v : Uniform S) :
    Uniform (down R S) := by
  intro x y
  apply Nat.eq_of_mul_eq_mul_right (size_pos R x.out)
  change size (down R S) x * _ = size (down R S) y * _
  rw [← ratio sub u,← ratio sub u]
  exact v _ _

/-- R is finer than S. The second field ensures every symbol is
attainable above every prefix. -/
structure Digit (R S : Setoid α) (n : ℕ) where
  read : α → Fin n
  step : ∀ x y, R.r x y ↔ S.r x y ∧ read x = read y
  free : ∀ x i, ∃ y, S.r x y ∧ read y = i

def radix (R S : Setoid α) (a : α) := size S a / size R a

def digit (sub : R ≤ S) (u : Uniform R) (v : Uniform S) (a : α) :
    Digit R S (radix R S a) := by
  let p := Quotient.mk R a
  let T := down R S
  have n : size T p = radix R S a := by
    have same : size S a = size S p.out := v _ _
    rw [radix,same,ratio sub u a,Nat.mul_div_cancel _ (size_pos R a)]
  let enc : {x // T.r x p} ≃ Fin (radix R S a) :=
    relabel (n.trans (Nat.card_fin _).symm)
  let e : Quotient R ≃ Quotient T × Fin (radix R S a) :=
    (split (quotient_uniform sub u v) p).trans (Equiv.prodCongr (Equiv.refl _) enc)
  have base (x y : α) :
      (e (Quotient.mk R x)).1 = (e (Quotient.mk R y)).1 ↔ S.r x y :=
    Quotient.eq.trans (down_mk sub x y)
  refine ⟨fun x => (e (Quotient.mk R x)).2, ?_, ?_⟩
  · intro x y
    rw [← base, ← Prod.ext_iff,e.injective.eq_iff]
    exact Quotient.eq.symm
  intro x i
  let y := e.symm ((e (Quotient.mk R x)).1,i)
  refine ⟨y.out,(base x y.out).mp ?_,?_⟩ <;>
    simp only [Quotient.out_eq,y,Equiv.apply_symm_apply]

#print axioms ratio
#print axioms quotient_uniform
#print axioms digit
end
end Graviterra.ChainFactor
