import TetraStereo.Gaussian.ScalarArithmetic
import TetraStereo.Gaussian.HatTable

/-!
# Graviterra — addition and comparison of restricted ranks

The comparison uses a left inverse on the selected image. The addition
law only needs stability under one of the two orthogonal projections.
-/

noncomputable section
namespace Graviterra.ProbabilityMask

open Set Function Hat ScalarTable ScalarTerms
variable {S : Hat.System} {J : Type} [Fintype J] {P : Set (J → Space S)}
  {X Y Z A B : AddMonoid.End (Space S)}

def cut (X : AddMonoid.End (Space S)) (P : Set (J → Space S)) : Set (J → Space S) :=
  ScalarTable.act X J '' P

omit [Fintype J] in
theorem unit (P : Set (J → Space S)) : cut 1 P = P := by
  change id '' P = P
  exact image_id _

theorem named (hp : (ambient S).alg.has P)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) : (ambient S).alg.has (cut X P) :=
  image_has (act_has hx) hp

theorem bounds (hp : (ambient S).alg.has P)
    (hx : (ambient S).alg.has (ScalarTerms.graph X)) : 0 ≤ rank (cut X P) ∧ rank (cut X P) ≤ rank P := by
  have h := nullity (ranks S) (act_has hx) hp
  exact ⟨nonneg (ranks S) (named hp hx),
    (le_add_of_nonneg_right (nonneg (ranks S) (part_has (act_has hx) hp))).trans_eq h.symm⟩

theorem compare (hp : (ambient S).alg.has P) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hy : (ambient S).alg.has (ScalarTerms.graph Y)) (ha : (ambient S).alg.has (ScalarTerms.graph A))
    (b : ∀ v ∈ P, B ∘ v ∈ P) (h : X = A * Y * B) : rank (cut X P) ≤ rank (cut Y P) := by
  apply le_trans _ (bounds (named hp hy) ha).2
  apply mono (ranks S) (named hp hx) (named (named hp hy) ha)
  rintro _ ⟨v,hv,rfl⟩
  rw [h]
  exact ⟨_,⟨_,b v hv,rfl⟩,rfl⟩

theorem sum (hp : (ambient S).alg.has P) (hx : (ambient S).alg.has (ScalarTerms.graph X))
    (hz : (ambient S).alg.has (ScalarTerms.graph Z)) (s : ∀ v ∈ P, Y ∘ v ∈ P)
    (h : Z = X + Y) (e : X * Z = X) (f : Z * Y = Y) (g : X * Y = 0) :
    rank (cut Z P) = rank (cut X P) + rank (cut Y P) := by
  have a : cut X (cut Z P) = cut X P := by
    unfold cut
    rw [image_image]
    have eq : ScalarTable.act X J ∘ ScalarTable.act Z J = ScalarTable.act X J :=
      funext fun _ => funext fun _ => DFunLike.congr_fun e _
    exact congrArg (fun t => t '' P) eq
  have b : part (ScalarTable.act X J) (cut Z P) = cut Y P := by
    apply Subset.antisymm
    · rintro _ ⟨⟨v,hv,rfl⟩,k⟩
      refine ⟨v,hv,?_⟩
      funext j
      have z : X (v j) = 0 := (DFunLike.congr_fun e _).symm.trans (congrFun k j)
      change Y (v j) = Z (v j)
      rw [h,AddMonoidHom.add_apply,z,zero_add]
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨_,s v hv,funext fun _ => DFunLike.congr_fun f _⟩,
      funext fun _ => DFunLike.congr_fun g _⟩
  rw [← a,← b]
  exact nullity (ranks S) (act_has hx) (named hp hz)

#print axioms unit
#print axioms named
#print axioms bounds
#print axioms compare
#print axioms sum

end Graviterra.ProbabilityMask
end
