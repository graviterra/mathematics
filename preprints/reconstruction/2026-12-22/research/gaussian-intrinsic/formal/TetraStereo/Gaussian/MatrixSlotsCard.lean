import TetraStereo.Gaussian.HatReadout
import TetraStereo.Gaussian.HatFunctions
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Graviterra — enough binary branches for every algebraic extension

One nonzero vector separates the elements of a field acting on the
arithmetic quotient. The action therefore bounds the ground field
by the continuum. An algebraic extension has at most this cardinal
since every polynomial contributes only finitely many roots.
-/

noncomputable section
namespace Graviterra.MatrixSlots

open Hat Function Cardinal Polynomial
open scoped Cardinal

variable {K L : Type} [Field K] [Field L] {S : Hat.System}

theorem one_vector (f : K →+* AddMonoid.End (Space S)) {x : Space S} (hx : x ≠ 0) :
    Injective (fun a => f a x) := by
  intro a b e
  by_contra ne
  have h : f (a-b) x = 0 := by rw [map_sub]; exact sub_eq_zero.mpr e
  have y : f ((a-b)⁻¹) (f (a-b) x) = x := by
    change (f ((a-b)⁻¹) * f (a-b)) x = x
    rw [← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ne),map_one]
    rfl
  rw [h,map_zero] at y
  exact hx y.symm

theorem field_bound (f : K →+* AddMonoid.End (Space S)) : #K ≤ 𝔠 := by
  letI := space_nontrivial S
  obtain ⟨x,hx⟩ := exists_ne (0 : Space S)
  exact (mk_le_of_injective (one_vector f hx)).trans (card_upper S)

theorem poly_bound (h : #K ≤ 𝔠) : #(K[X]) ≤ 𝔠 := by
  have e : Injective (fun p : K[X] => p.coeff) := fun _ _ eq =>
    Polynomial.ext (congrFun eq)
  apply (mk_le_of_injective e).trans
  rw [mk_arrow,lift_id,lift_id,mk_nat]
  exact (power_le_power_right h).trans_eq continuum_power_aleph0

variable [Algebra K L]

theorem extension_bound (h : #K ≤ 𝔠) (hi : ∀ x : L, IsIntegral K x) : #L ≤ 𝔠 := by
  have v (x : L) : ∃ p : K[X], x ∈ p.aroots L := by
    obtain ⟨p,hp,e⟩ := hi x
    exact ⟨p,Polynomial.mem_aroots.mpr ⟨hp.ne_zero,e⟩⟩
  choose p hp using v
  let F (q : K[X]) := {x : L // x ∈ q.aroots L}
  let c : L → Σ q, F q := fun x => ⟨p x,x,hp x⟩
  have e : Injective c := fun _ _ t => congrArg (fun z : Σ q, F q => z.2.val) t
  calc
    #L ≤ #(Σ q, F q) := mk_le_of_injective e
    _ = Cardinal.sum (fun q => #(F q)) := mk_sigma _
    _ ≤ Cardinal.sum.{0,0} (fun _ : K[X] => ℵ₀) :=
      sum_le_sum _ _ (fun q => (Multiset.finite_toSet (q.aroots L)).lt_aleph0.le)
    _ = #(K[X]) * ℵ₀ := sum_const' _ _
    _ ≤ 𝔠 * ℵ₀ := mul_le_mul_left (poly_bound h) _
    _ = 𝔠 := continuum_mul_aleph0

theorem branches (f : K →+* AddMonoid.End (Space S)) (hi : ∀ x : L, IsIntegral K x) :
    Nonempty (L ↪ Path) :=
  (Cardinal.le_def _ _).mp ((extension_bound (field_bound f) hi).trans_eq card_path.symm)

#print axioms one_vector
#print axioms field_bound
#print axioms poly_bound
#print axioms extension_bound
#print axioms branches

end Graviterra.MatrixSlots
