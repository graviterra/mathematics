import TetraStereo.Gaussian.MatrixSlotsRing

/-!
# Graviterra — stability for individual arithmetic predicates

No countability or generated-language hypothesis is imposed on the
predicate. The endomorphisms mapping it into itself form a subring,
and each nonzero member of a represented field therein acts onto it.
-/

noncomputable section
namespace Graviterra.MatrixSlots
open Hat Set

variable {S : Hat.System} {J : Type} [Fintype J] {P : Set (J → Space S)}

def stable (hp : (ambient S).alg.has P) : Subring (AddMonoid.End (Space S)) where
  carrier := {A | ∀ x ∈ P, A ∘ x ∈ P}
  zero_mem' := fun _ _ => (ambient S).zero hp
  one_mem' := fun _ hx => hx
  mul_mem' := fun ha hb x hx => ha _ (hb x hx)
  add_mem' := by
    intro A B ha hb x hx
    have q := (ambient S).diff hp (ha x hx)
      ((ambient S).diff hp ((ambient S).zero hp) (hb x hx))
    rw [zero_sub,sub_neg_eq_add] at q
    exact q
  neg_mem' := by
    intro A ha x hx
    have q := (ambient S).diff hp ((ambient S).zero hp) (ha x hx)
    rw [zero_sub] at q
    exact q

theorem stable_fixed {K : Type} [Field K] (f : K →+* AddMonoid.End (Space S))
    (hp : (ambient S).alg.has P) (h : ∀ x, f x ∈ stable hp)
    (a : K) (ha : a ≠ 0) : (fun v => f a ∘ v) '' P = P := by
  refine Subset.antisymm (image_subset_iff.mpr fun x hx => h a x hx) ?_
  intro x hx
  refine ⟨f a⁻¹ ∘ x,h _ x hx,funext fun j => ?_⟩
  change (f a * f a⁻¹) (x j) = x j
  rw [← map_mul,mul_inv_cancel₀ ha,map_one]
  rfl

#print axioms stable
#print axioms stable_fixed

end Graviterra.MatrixSlots
