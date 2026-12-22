import TetraStereo.Gaussian.MatrixSlotsHull
import TetraStereo.Gaussian.ScalarResolvent
import TetraStereo.Gaussian.ShearDyadicRows

/-!
# Graviterra — operator rows over central coefficients

The same finite row acts separately on each component of a tuple.
Centrality makes these rows equivariant under every arithmetic
operator, hence under the preservers of the observation language.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Fixed
open Hat ScalarTable ScalarTerms Function

variable {S : Hat.System} {I J A : Type} [Fintype I] [Fintype J]
  {D : Old (Space S)} {Q : Set (J → Space S)}

lemma Map.sum (T : A → (I → Space S) →+ (J → Space S))
    (h : ∀ a, Map D (T a)) (s : Finset A) : Map D (∑ i ∈ s, T i : (I → Space S) →+ (J → Space S)) := by
  classical
  have z : (ambient S).alg.has (plot (0 : (I → Space S) →+ (J → Space S))) :=
    (ambient S).alg.pull (Sum.inr : J → I ⊕ J) (bot_has (ambient S).alg)
  refine ⟨?_,?_⟩
  · induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact z
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      simpa only [zero_sub,sub_neg_eq_add] using
        minus_has (ranks S) (h a).arithmetic (minus_has (ranks S) z ih)
  intro Z hz hs v
  funext j
  simp only [Shear.OrbitTest.sum_eval,Finset.sum_apply,comp_apply,
    fun a => (h a).equivariant Z hz hs,map_sum]

theorem Guard.sum (q : Guard D Q) (T : A → J → Space S)
    (h : ∀ a, T a ∈ Q) (s : Finset A) : (∑ a ∈ s, T a) ∈ Q := by
  classical
  have z := (ambient S).zero q.arithmetic
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact z
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    simpa only [zero_sub,sub_neg_eq_add] using
      (ambient S).diff q.arithmetic (h a) ((ambient S).diff q.arithmetic z ih)

variable [Fintype A]

def weighted (T : A → AddMonoid.End (Space S)) (i : A → J → I) :
    (I → Space S) →+ (J → Space S) :=
  ∑ a, (act (T a) J).comp (select (i a))

omit [Fintype I] [Fintype J] in
theorem weighted_at (T : A → AddMonoid.End (Space S)) (i : A → J → I)
    (v : I → Space S) (j : J) : weighted T i v j = ∑ a, T a (v (i a j)) := by
  simp only [weighted,Shear.OrbitTest.sum_eval,Finset.sum_apply]
  rfl

theorem central_row {T : A → AddMonoid.End (Space S)}
    (h : ∀ a, Central (ambient S) (T a)) (i : A → J → I) : Map D (weighted T i) :=
  Map.sum (fun a => (act (T a) J).comp (select (i a)))
    (fun a => ⟨map_has (h a).1 (i a),fun Z hz _ v => funext fun j =>
      (h a).2 Z hz (v (i a j))⟩) Finset.univ

#print axioms Map.sum
#print axioms Guard.sum
#print axioms weighted_at
#print axioms central_row

end Graviterra.MatrixSlots.Fixed
