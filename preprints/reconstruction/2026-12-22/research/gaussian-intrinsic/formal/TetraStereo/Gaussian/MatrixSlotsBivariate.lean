import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.BigOperators.Fin

/-!
# Graviterra — an explicit bivariate relation with nonvanishing top row

Clear denominators in a polynomial over K(t), then group its terms
by powers of t. If x is transcendental over K, the leading row in t
gives a nonzero value upon evaluation at x.
-/

noncomputable section
namespace Graviterra.MatrixSlots.Bivariate
open Polynomial
open scoped nonZeroDivisors

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem top {k : ℕ} {c : Fin (k+1) → K} (x : L) (hx : Transcendental K x)
    (j : Fin (k+1)) (hj : c j ≠ 0) :
    ∑ i, algebraMap K L (c i) * x^i.val ≠ 0 := by
  let p : K[X] := ∑ i, C (c i) * X^i.val
  have hp : p.coeff j.val = c j := by
    simp only [p,finset_sum_coeff,coeff_C_mul_X_pow,Fin.val_inj]
    simp
  intro h
  apply hx
  refine ⟨p,fun he => hj (by rw [← hp,he,coeff_zero]),?_⟩
  simpa only [p,map_sum,map_mul,aeval_C,map_pow,aeval_X] using h

theorem largest (q : Polynomial (K[X])) (hne : q ≠ 0) :
    ∃ d : ℕ, (∀ j : Fin (q.natDegree+1), (q.coeff j.val).natDegree ≤ d) ∧
      ∃ j : Fin (q.natDegree+1), (q.coeff j.val).coeff d ≠ 0 := by
  let A := fun j : Fin (q.natDegree+1) => (q.coeff j.val).natDegree
  let d := Finset.univ.sup A
  have b (j) : A j ≤ d := Finset.le_sup (f := A) (Finset.mem_univ j)
  refine ⟨d,b,?_⟩
  suffices ∃ j, d = A j ∧ q.coeff j.val ≠ 0 by
    obtain ⟨j,e,h⟩ := this
    refine ⟨j,?_⟩
    rw [e]
    exact leadingCoeff_ne_zero.mpr h
  by_cases h : d = 0
  · let j : Fin (q.natDegree+1) := Fin.last _
    exact ⟨j,le_antisymm (h.trans_le (Nat.zero_le _)) (b j),leadingCoeff_ne_zero.mpr hne⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty A
  refine ⟨j,hj,?_⟩
  intro hz
  apply h
  exact hj.trans ((congrArg natDegree hz).trans natDegree_zero)

#print axioms top
#print axioms largest

theorem regroup {x t : L} (hx : Transcendental K x)
    (q : Polynomial (K[X])) (hne : q ≠ 0)
    (e : q.eval₂ (aeval t).toRingHom x = 0) :
    ∃ d k : ℕ, ∃ c : Fin (d+1) → Fin (k+1) → K,
      (∑ i, (∑ j, algebraMap K L (c i j) * x^j.val) * t^i.val) = 0 ∧
      (∑ j, algebraMap K L (c (Fin.last d) j) * x^j.val) ≠ 0 := by
  obtain ⟨d,le,j,h⟩ := largest q hne
  let c (i : Fin (d+1)) (j : Fin (q.natDegree+1)) := (q.coeff j.val).coeff i.val
  refine ⟨d,q.natDegree,c,?_,top x hx j h⟩
  rw [eval₂_eq_sum_range,← Fin.sum_univ_eq_sum_range] at e
  rw [← e]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  change _ = aeval t (q.coeff b.val) * _
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (le b)),← Fin.sum_univ_eq_sum_range,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Algebra.smul_def]
    exact mul_right_comm _ _ _

variable [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]

theorem clear_denominators (x : L) (h : IsIntegral (RatFunc K) x) :
    ∃ q : Polynomial (K[X]), q ≠ 0 ∧
      q.eval₂ (aeval (algebraMap (RatFunc K) L RatFunc.X)).toRingHom x = 0 := by
  obtain ⟨p,m,e⟩ := h
  let M := (K[X])⁰
  refine ⟨IsLocalization.integerNormalization M p,?_,?_⟩
  · exact mt (IsFractionRing.integerNormalization_eq_zero_iff (A := K[X])).mp m.ne_zero
  have a : (aeval (algebraMap (RatFunc K) L RatFunc.X) : K[X] →ₐ[K] L).toRingHom =
      (algebraMap (RatFunc K) L).comp (algebraMap (K[X]) (RatFunc K)) := by
    apply RingHom.ext
    intro b
    let F := IsScalarTower.toAlgHom K (RatFunc K) L
    exact (aeval_algHom_apply F (RatFunc.X : RatFunc K) b).trans
      (congrArg F (RatFunc.aeval_X_left_eq_algebraMap b))
  rw [a]
  exact IsLocalization.integerNormalization_eval₂_eq_zero M (algebraMap (RatFunc K) L) p e

theorem relation (x : L) (hx : Transcendental K x) (h : IsIntegral (RatFunc K) x) :
    ∃ d k : ℕ, ∃ c : Fin (d+1) → Fin (k+1) → K,
      (∑ i, (∑ j, algebraMap K L (c i j) * x^j.val) *
        (algebraMap (RatFunc K) L RatFunc.X)^i.val) = 0 ∧
      (∑ j, algebraMap K L (c (Fin.last d) j) * x^j.val) ≠ 0 := by
  obtain ⟨q,hq,e⟩ := clear_denominators (K := K) x h
  exact regroup hx q hq e

#print axioms regroup
#print axioms clear_denominators
#print axioms relation

end Graviterra.MatrixSlots.Bivariate
