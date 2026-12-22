import TetraStereo.Gaussian.HatTable
import TetraStereo.Gaussian.ScalarTransport
import TetraStereo.Gaussian.ScalarResolvent
import TetraStereo.Gaussian.ShearDyadicRows

/-!
# Graviterra — the subring of admissible arithmetic operators

Membership means an arithmetic graph, preservation by inclusion of
every old predicate in every finite arity, and commutation with
a prescribed generator. For units of a represented field, preservation
upgrades to setwise equality. Commutation with the full arithmetic
center is automatic.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Hat ScalarTable ScalarTerms Shear Set

variable {S : Hat.System} {D : Old (Space S)}
  {A B : AddMonoid.End (Space S)}

def Arithmetic (A : AddMonoid.End (Space S)) :=
  (ambient S).alg.has (ScalarTerms.graph A)

lemma add_arithmetic (h : Arithmetic A) (g : Arithmetic B) : Arithmetic (A+B) := by
  let T : Bool → AddMonoid.End (Space S) := fun i => if i then A else B
  have v : ∀ i, (ambient S).alg.has (ScalarTerms.graph (T i)) := by
    rintro (_|_)
    · exact g
    exact h
  have q := OrbitTest.graph_sum (ranks S) v
  rw [Fintype.sum_bool] at q
  exact q

lemma neg_arithmetic (h : Arithmetic A) : Arithmetic (-A) := by
  have e : (ambient S).alg.has (ScalarTerms.graph (-1 : AddMonoid.End (Space S))) := by
    have a := has_graph S (-1)
    rw [map_neg,map_one] at a
    exact a
  rw [show -A = (-1 : AddMonoid.End (Space S)) * A from AddMonoidHom.ext fun _ => rfl]
  exact OrbitTest.graph_mul e h

def admissible (inc : InAmbient (ambient S) D) (U : AddMonoid.End (Space S)) :
    Subring (AddMonoid.End (Space S)) where
  carrier := {A | Arithmetic A ∧ Preserves D A ∧ A * U = U * A}
  zero_mem' := by
    refine ⟨?_,fun {_} [_] {_} h _ _ => (ambient S).zero (inc h),
      AddMonoidHom.ext fun _ => (_root_.map_zero U).symm⟩
    have a := has_graph S 0
    rw [_root_.map_zero] at a
    exact a
  one_mem' := ⟨(ambient S).alg.diag,fun {_} [_] {_} _ _ h => h,by rw [one_mul,mul_one]⟩
  mul_mem' := by
    rintro A B ⟨ha,ga,ca⟩ ⟨hb,gb,cb⟩
    refine ⟨OrbitTest.graph_mul (D := (ambient S).alg) ha hb,
      fun {_} [_] {_} h x hx => ga h _ (gb h x hx),?_⟩
    rw [mul_assoc,cb,← mul_assoc,ca,mul_assoc]
  add_mem' := by
    rintro A B ⟨ha,ga,ca⟩ ⟨hb,gb,cb⟩
    refine ⟨add_arithmetic ha hb,?_,AddMonoidHom.ext fun x =>
      (congrArg₂ (· + ·) (DFunLike.congr_fun ca x) (DFunLike.congr_fun cb x)).trans
        (map_add U (A x) (B x)).symm⟩
    intro J _ P hp x hx
    have e := inc hp
    have g := (ambient S).diff e (ga hp x hx) ((ambient S).diff e ((ambient S).zero e) (gb hp x hx))
    rw [zero_sub,sub_neg_eq_add] at g
    exact g
  neg_mem' := by
    rintro A ⟨ha,ga,ca⟩
    refine ⟨neg_arithmetic ha,?_,AddMonoidHom.ext fun x =>
      (congrArg Neg.neg (DFunLike.congr_fun ca x)).trans (map_neg U (A x)).symm⟩
    intro J _ P hp x hx
    have e := inc hp
    have g := (ambient S).diff e ((ambient S).zero e) (ga hp x hx)
    rw [zero_sub] at g
    exact g

theorem full_center (h : Arithmetic A) (z : Space S → Space S)
    (hz : Central (ambient S) z) (x : Space S) : A (z x) = z (A x) :=
  (hz.2 _ h x).symm

theorem fixed {K : Type} [Field K] (f : K →+* AddMonoid.End (Space S))
    (h : ∀ a, Preserves D (f a)) {J : Type} [Fintype J] {P : Set (J → Space S)}
    (hp : D.has P) (a : K) (ha : a ≠ 0) : (fun v => f a ∘ v) '' P = P := by
  refine Subset.antisymm (image_subset_iff.mpr fun x hx => h a hp x hx) ?_
  intro x hx
  refine ⟨f a⁻¹ ∘ x,h _ hp x hx,funext fun j => ?_⟩
  change (f a * f a⁻¹) (x j) = x j
  rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  rfl

#print axioms add_arithmetic
#print axioms neg_arithmetic
#print axioms admissible
#print axioms full_center
#print axioms fixed

end Graviterra.MatrixSlots
