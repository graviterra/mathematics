import TetraStereo.Gaussian.ProbabilityWeightsCore
import Mathlib.Tactic.Abel

/-!
# Graviterra — detecting the missing component by a quadratic equation

The sum of the ordinary eigenspaces is exactly the kernel of the
product of the two linear factors. This identity holds on arbitrary
additive groups of the indicated type. The two projections need
no division since the two eigenvalues differ by a unit.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat ScalarTable ScalarTerms

variable {S : Hat.System} {X F : Space S →+ Space S}
local notation "e₁" => AddMonoidHom.id (Space S)
local notation "e₂" => AddMonoidHom.id (Space S) + AddMonoidHom.id (Space S)

theorem eigen_zero (h : (ambient S).alg.has (coincide F X)) :
    rank (coincide F X) = 0 ↔ ¬ ∃ x, x ≠ 0 ∧ X x = F x := by
  constructor
  · rintro eq ⟨x,hx,e⟩
    have ne : ({0} : Set (Unit → Space S)) ≠ coincide F X := by
      intro a
      have b : (fun _ : Unit => x) ∈ ({0} : Set (Unit → Space S)) := a.symm.subset e.symm
      exact hx (congrFun (show (fun _ : Unit => x) = 0 from b) ())
    have t : rank ({0} : Set (Unit → Space S)) < rank (coincide F X) :=
      (ranks S).strict (bot_has _) h (singleton_subset_iff.mpr ((ambient S).zero h)) ne
    exact t.ne ((ranks S).empty.trans eq.symm)
  intro no
  have e : coincide F X = {0} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr ((ambient S).zero h))
    intro v hv
    have z : v () = 0 := by
      by_contra nz
      exact no ⟨v (),nz,(show F (v ()) = X (v ()) from hv).symm⟩
    exact funext fun _ => z
  rw [e]
  exact (ranks S).empty

def quadratic (X : Space S →+ Space S) (x : Space S) : Prop :=
  X (X x - x) = (X x - x) + (X x - x)

theorem quadratic_kernel (X : Space S →+ Space S) :
    plus (coincide e₁ X) (coincide (e₂) X) = {v : Unit → Space S | quadratic X (v ())} := by
  ext v
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    have a : X (x ()) = x () := (show x () = X (x ()) from hx).symm
    have b : X (y ()) = y () + y () := (show y () + y () = X (y ()) from hy).symm
    have e : X ((x+y) ()) - (x+y) () = y () := by
      rw [Pi.add_apply,map_add,a,b]
      abel
    change quadratic X ((x+y) ())
    rw [quadratic,e,b]
  intro h
  let w := X (v ()) - v ()
  have hy : X w = w + w := h
  refine ⟨fun _ => v () - w,?_,fun _ => w,hy.symm,?_⟩
  · change v () - w = X (v () - w)
    rw [map_sub,hy]
    unfold w
    abel
  exact funext fun _ => sub_add_cancel _ _

theorem eigen_sum (p : (ambient S).alg.has (coincide e₁ X))
    (q : (ambient S).alg.has (coincide (e₂) X)) :
    rank (plus (coincide e₁ X) (coincide (e₂) X)) =
      rank (coincide e₁ X) + rank (coincide (e₂) X) := by
  have zero : coincide e₁ X ∩ coincide (e₂) X = {0} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr
      ((ambient S).zero ((ambient S).alg.cap p q)))
    intro v hv
    have e : v () + 0 = v () + v () :=
      (add_zero _).trans ((show v () = X (v ()) from hv.1).trans
        (show v () + v () = X (v ()) from hv.2).symm)
    exact funext fun _ => (add_left_cancel e).symm
  have h := modular (ranks S) p q
  rw [zero,(ranks S).empty,add_zero] at h
  exact h

theorem third_zero (p : (ambient S).alg.has (coincide e₁ X))
    (q : (ambient S).alg.has (coincide (e₂) X)) :
    1 - rank (coincide e₁ X) - rank (coincide (e₂) X) = 0 ↔
      ¬ ∃ x, ¬quadratic X x := by
  let W := plus (coincide e₁ X) (coincide (e₂) X)
  have full : rank (univ : Set (Unit → Space S)) = 1 := by
    have e : rank (univ : Set (Unit → Space S)) = (Fintype.card Unit : ℝ) := (ranks S).whole
    simpa using e
  rw [← sub_add_eq_sub_sub,← eigen_sum p q,sub_eq_zero,← full]
  constructor
  · rintro eq ⟨x,bad⟩
    have ne : W ≠ univ := by
      intro e
      have h : (fun _ : Unit => x) ∈ W := e.symm.subset (mem_univ _)
      rw [show W = _ from quadratic_kernel X] at h
      exact bad h
    exact ((ranks S).strict (plus_has (ranks S) p q) (ambient S).alg.full
      (subset_univ _) ne).ne eq.symm
  intro no
  rw [quadratic_kernel,show {v : Unit → Space S | quadratic X (v ())} = univ from
    eq_univ_of_forall fun v => Classical.byContradiction fun bad => no ⟨v (),bad⟩]

#print axioms eigen_zero
#print axioms quadratic_kernel
#print axioms eigen_sum
#print axioms third_zero

end Graviterra.ProbabilityMask
