import TetraStereo.Combinatorics.ShortDescentAvoid

/-!
# A prime-field projection avoiding scalar and determinant zeros

Start from the identity map on a finite extension. Replace its values
on a prime-field basis one at a time. Along each replacement the
product of all required scalars and determinants is a polynomial of
degree at most the number of scalars plus twice the number of minors.
Its old value is nonzero, so it cannot vanish at every prime-field
choice if this degree bound is less than p.
-/
namespace Zakharov.Transport
open Polynomial Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]

namespace Quadratic

theorem specialize [Finite K] (Good : (K → K) → Prop) (initial : Good id)
    (lines : ∀ (f : K →ₗ[ZMod p] K) (u : K →ₗ[ZMod p] ZMod p) (a : K),
      ∃ P : K[X], P.natDegree < p ∧ ∀ t : K,
        P.eval t ≠ 0 ↔ Good (fun x => f x + u x • (t - a))) :
    ∃ φ : K →ₗ[ZMod p] ZMod p, Good (fun x => algebraMap (ZMod p) K (φ x)) := by
  classical
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let B := Module.finBasis (ZMod p) K
  have step (S : Finset (Fin (Module.finrank (ZMod p) K))) :
      ∃ f : K →ₗ[ZMod p] K, Good f ∧
        ∀ i ∈ S, ∃ t, f (B i) = algebraMap (ZMod p) K t := by
    induction S using Finset.induction_on with
    | empty => exact ⟨LinearMap.id,initial,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨f,hf,old⟩ := ih
      obtain ⟨P,hdeg,eval⟩ := lines f (B.coord i) (f (B i))
      have nz : P.eval (f (B i)) ≠ 0 := (eval _).mpr (by simpa using hf)
      obtain ⟨t,ht⟩ : ∃ t : ZMod p, P.eval (algebraMap (ZMod p) K t) ≠ 0 := by
        by_contra! bad
        have zero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
          (algebraMap (ZMod p) K).injective bad (by simpa [ZMod.card] using hdeg)
        exact nz (by rw [zero,eval_zero])
      refine ⟨f + (B.coord i).smulRight (algebraMap (ZMod p) K t - f (B i)),
        (eval _).mp ht,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|mem
      · exact ⟨t,by simp [Module.Basis.coord_apply]⟩
      · obtain ⟨v,hv⟩ := old j mem
        have ne : i ≠ j := fun e => hi (e.symm ▸ mem)
        exact ⟨v,by simp [Module.Basis.coord_apply,ne,hv]⟩
  obtain ⟨f,hf,full⟩ := step univ
  choose w hw using fun i => full i (mem_univ _)
  let φ := B.constr (ZMod p) w
  have eq : (Algebra.linearMap (ZMod p) K).comp φ = f := by
    apply B.ext
    intro i
    simpa [φ] using (hw i).symm
  exact ⟨φ,by change Good ((Algebra.linearMap (ZMod p) K).comp φ); rw [eq]; exact hf⟩

private theorem prod_bound {I : Type} (s : Finset I) (f : I → K[X]) (d : ℕ)
    (h : ∀ i, (f i).natDegree ≤ d) :
    (∏ i ∈ s, f i).natDegree ≤ d * s.card := by
  apply (natDegree_prod_le _ _).trans
  simpa [mul_comm] using (sum_le_sum (s:=s) (fun i _ => h i))

theorem polynomial (s : Finset K) (D : Finset ((Fin 2 → K) × (Fin 2 → K)))
    (h : s.card + 2 * D.card < p) (f : K →ₗ[ZMod p] K)
    (u : K →ₗ[ZMod p] ZMod p) (a : K) :
    ∃ P : K[X], P.natDegree < p ∧ ∀ t : K,
      P.eval t ≠ 0 ↔
      (∀ x ∈ s, f x + u x • (t-a) ≠ 0) ∧
      ∀ z ∈ D, (f (z.1 0) + u (z.1 0) • (t-a)) * (f (z.2 1) + u (z.2 1) • (t-a)) -
        (f (z.1 1) + u (z.1 1) • (t-a)) * (f (z.2 0) + u (z.2 0) • (t-a)) ≠ 0 := by
  let F (x : K) := C (f x) + C (algebraMap (ZMod p) K (u x)) * (X - C a)
  let M (z : (Fin 2 → K) × (Fin 2 → K)) :=
    F (z.1 0) * F (z.2 1) - F (z.1 1) * F (z.2 0)
  have deg (x) : (F x).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le (by simp)
    exact natDegree_mul_le.trans (by simp)
  have two (z) : (M z).natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (Nat.add_le_add (deg _) (deg _)))
      (natDegree_mul_le.trans (Nat.add_le_add (deg _) (deg _)))
  refine ⟨(∏ x ∈ s, F x) * (∏ z ∈ D, M z),?_,?_⟩
  · exact natDegree_mul_le.trans_lt ((Nat.add_le_add (prod_bound s F 1 deg)
      (prod_bound D M 2 two)).trans_lt (by simpa using h))
  · intro t
    simp only [eval_mul,eval_prod,ne_eq,mul_eq_zero,not_or,prod_eq_zero_iff,
      not_exists,not_and]
    simp [M,F,Algebra.smul_def]

end Quadratic

theorem avoid_minors [Finite K] (s : Finset K) (D : Finset ((Fin 2 → K) × (Fin 2 → K)))
    (h : s.card + 2 * D.card < p) (hne : ∀ a ∈ s, a ≠ 0)
    (hd : ∀ z ∈ D, z.1 0 * z.2 1 - z.1 1 * z.2 0 ≠ 0) :
    ∃ φ : K →ₗ[ZMod p] ZMod p, (∀ a ∈ s, φ a ≠ 0) ∧
      ∀ z ∈ D, φ (z.1 0) * φ (z.2 1) - φ (z.1 1) * φ (z.2 0) ≠ 0 := by
  let Good (f : K → K) := (∀ a ∈ s, f a ≠ 0) ∧
    ∀ z ∈ D, f (z.1 0) * f (z.2 1) - f (z.1 1) * f (z.2 0) ≠ 0
  obtain ⟨φ,scalars,minors⟩ := Quadratic.specialize Good ⟨hne,hd⟩ (Quadratic.polynomial s D h)
  refine ⟨φ,?_,?_⟩
  · intro a ha eq
    exact scalars a ha (by simp only [eq,map_zero])
  · intro z hz eq
    apply minors z hz
    simpa only [map_sub,map_mul,map_zero] using congrArg (algebraMap (ZMod p) K) eq

assert_kernel_only Quadratic.specialize
assert_kernel_only Quadratic.polynomial
assert_kernel_only avoid_minors
#print axioms Zakharov.Transport.avoid_minors
end Zakharov.Transport
