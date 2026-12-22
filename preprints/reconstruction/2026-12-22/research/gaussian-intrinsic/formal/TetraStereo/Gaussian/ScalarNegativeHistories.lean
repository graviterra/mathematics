import TetraStereo.Gaussian.ScalarReachLimit
import TetraStereo.Gaussian.ScalarArity

/-!
# Graviterra — three independent histories

The constant, doubling and vanishing histories are independent from
their first three observations. Their ranks add inside any arithmetic
relation containing all three spaces of histories.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Set Function Hat ScalarTerms ScalarTable
variable {S : Hat.System} {I : Type} [Fintype I] {P A B C : Set (I → Space S)}

theorem direct (a : Named A) (b : Named B) (dis : ∀ w ∈ A, w ∈ B → w = 0) :
    rank (plus A B) = rank A + rank B := by
  have e : A ∩ B = {0} :=
    Subset.antisymm (fun w hw => dis w hw.1 hw.2)
      (singleton_subset_iff.mpr ⟨(ambient S).zero a,(ambient S).zero b⟩)
  have m : rank (plus A B) + rank (A ∩ B) = rank A + rank B := modular (ranks S) a b
  have z : rank ({0} : Set (I → Space S)) = 0 := (ranks S).empty
  rwa [e,z,add_zero] at m

theorem join_subset (p : Named P) (x : A ⊆ P) (y : B ⊆ P) : plus A B ⊆ P := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  simpa only [zero_sub,sub_neg_eq_add] using
    (ambient S).diff p (x ha) ((ambient S).diff p ((ambient S).zero p) (y hb))

theorem three (p : Named P) (a : Named A) (b : Named B) (c : Named C)
    (x : A ⊆ P) (y : B ⊆ P) (z : C ⊆ P)
    (r s : I)
    (ca : ∀ w ∈ A, w s = w r ∧ (w r = 0 → w = 0))
    (cb : ∀ w ∈ B, w s = w r + w r ∧ (w r = 0 → w = 0))
    (cc : ∀ w ∈ C, w s = 0 ∧ w r = 0) :
    rank A + rank B + rank C ≤ rank P := by
  have h := plus_has (ranks S) a b
  have f : rank (plus A B) = rank A + rank B := by
    apply direct a b
    intro w hw g
    apply (cb _ g).2
    exact add_left_cancel (((cb w g).1.symm.trans (ca w hw).1).trans (add_zero _).symm)
  have e : rank (plus (plus A B) C) = rank (plus A B) + rank C := by
    apply direct h c
    rintro _ ⟨u,hu,v,hv,rfl⟩ g
    have t : u s + v s = 0 := (cc _ g).1
    have k : u r + v r = 0 := (cc _ g).2
    rw [(ca u hu).1,(cb v hv).1,← add_assoc,k,zero_add] at t
    rw [(cb v hv).2 t,add_zero,(ca u hu).2 (by rw [t,add_zero] at k; exact k)]
  rw [← f,← e]
  exact mono (ranks S) (plus_has (ranks S) h c) p (join_subset p (join_subset p x y) z)

#print axioms direct
#print axioms join_subset
#print axioms three

end Graviterra.Gaussian.Cycle.Fork
end
