import TetraStereo.Gaussian.HatDouble
import TetraStereo.Gaussian.ProbabilityMaskAbsorb

/-!
# Graviterra — doubling arithmetic projections inside a preserver ring

Fix any family of additive maps. Keep every arithmetic predicate stable
under all of them. The ring of maps preserving these predicates contains
the original family and both directions of the arithmetic doubling.
-/

noncomputable section
namespace Graviterra.ProbabilityMask

open Set Function Hat
variable {S : Hat.System} {L : Type} (G : L → AddMonoid.End (Space S))

def ringOf : Subring (AddMonoid.End (Space S)) where
  carrier := {T | ∀ {J : Type} [Fintype J] {P : Set (J → Space S)}, (ambient S).alg.has P →
    (∀ i, ∀ v ∈ P, G i ∘ v ∈ P) → ∀ v ∈ P, T ∘ v ∈ P}
  one_mem' := fun {_} [_] {_} _ _ _ h => h
  mul_mem' := fun {_} {_} h k {_} [_] {_} hp a v hv => h hp a _ (k hp a v hv)
  zero_mem' := fun {_} [_] {_} hp _ _ _ => (ambient S).zero hp
  add_mem' := by
    intro X Y x y J _ P hp a v hv
    have z := (ambient S).diff hp (x hp a v hv) ((ambient S).diff hp ((ambient S).zero hp)
      (y hp a v hv))
    rw [zero_sub,sub_neg_eq_add] at z
    exact z
  neg_mem' := by
    intro X x J _ P hp a v hv
    have z := (ambient S).diff hp ((ambient S).zero hp) (x hp a v hv)
    rw [zero_sub] at z
    exact z

theorem generator (i : L) : G i ∈ ringOf G :=
  fun {_} [_] {_} _ a => a i

theorem commutes {X T : AddMonoid.End (Space S)} (h : X ∈ ringOf G)
    (ht : (ambient S).alg.has (ScalarTerms.graph T)) (g : ∀ i, Commute T (G i)) : X*T = T*X := by
  apply AddMonoidHom.ext
  intro x
  have s (i) : ∀ v ∈ ScalarTerms.graph T, G i ∘ v ∈ ScalarTerms.graph T := by
    intro v hv
    exact (DFunLike.congr_fun (g i).eq _).trans (congrArg (G i) hv)
  exact (h ht s (ScalarLift.pair x (T x)) rfl).symm

theorem doubles [Module ℚ (Space S)] {p : AddMonoid.End (Space S)}
    (hp : p ∈ ringOf G) (pp : p*p = p)
    (h : (ambient S).alg.has (ScalarTerms.graph p)) : Doubles (ringOf G) p := by
  obtain ⟨e,he,eg⟩ := double_graphs S
  let f : AddMonoid.End (Space S) := (e.symm.toLinearMap.comp (LinearMap.inl ℚ _ _)).toAddMonoidHom
  let w : AddMonoid.End (Space S) := (e.symm.toLinearMap.comp (LinearMap.inr ℚ _ _)).toAddMonoidHom
  let g : AddMonoid.End (Space S) := ((LinearMap.fst ℚ _ _).comp e.toLinearMap).toAddMonoidHom
  let v : AddMonoid.End (Space S) := ((LinearMap.snd ℚ _ _).comp e.toLinearMap).toAddMonoidHom
  have hf (x) : e (f x) = (x,0) := e.apply_symm_apply _
  have hw (x) : e (w x) = (0,x) := e.apply_symm_apply _
  have a : f ∈ ringOf G := by
    intro J _ P q _ x hx
    apply (he q _).mpr
    rw [← comp_assoc,show e ∘ f = fun x => (x,0) from funext hf]
    exact ⟨hx,(ambient S).zero q⟩
  have b : w ∈ ringOf G := by
    intro J _ P q _ x hx
    apply (he q _).mpr
    rw [← comp_assoc,show e ∘ w = fun x => (0,x) from funext hw]
    exact ⟨(ambient S).zero q,hx⟩
  have c : g ∈ ringOf G := fun {_} [_] {_} q _ x hx => ((he q x).mp hx).1
  have d : v ∈ ringOf G := fun {_} [_] {_} q _ x hx => ((he q x).mp hx).2
  refine double hp pp a c b d (AddMonoidHom.ext fun x => congrArg Prod.fst (hf x))
    (AddMonoidHom.ext fun x => congrArg Prod.snd (hw x))
    (AddMonoidHom.ext fun x => congrArg Prod.fst (hw x))
    (AddMonoidHom.ext fun x => congrArg Prod.snd (hf x)) ?_ ?_ ?_
  · apply AddMonoidHom.ext
    intro x
    apply e.injective
    change e (f (g x) + w (v x)) = e x
    rw [map_add,hf,hw]
    exact Prod.ext (add_zero (g x)) (zero_add (v x))
  · apply AddMonoidHom.ext
    intro x
    apply e.injective
    change e (f (p x)) = e (p (f x))
    rw [hf,eg p h,hf]
    exact Prod.ext rfl (AddMonoidHom.map_zero p).symm
  apply AddMonoidHom.ext
  intro x
  apply e.injective
  change e (w (p x)) = e (p (w x))
  rw [hw,eg p h,hw]
  exact Prod.ext (AddMonoidHom.map_zero p).symm rfl

#print axioms generator
#print axioms commutes
#print axioms doubles

end Graviterra.ProbabilityMask
end
