import TetraStereo.Combinatorics.TernarySharp
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! # Zero Wronskian below the characteristic -/
namespace Zakharov.Plane
open Polynomial Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {A B : (ZMod p)[X]}

theorem small_constant (ha : A.natDegree < p) (hz : derivative A = 0) :
    A = C (A.coeff 0) := by
  apply eq_C_of_natDegree_eq_zero
  by_contra ne
  let m := A.natDegree - 1
  have hm : m+1 = A.natDegree := by unfold m; omega
  have fact : (A.natDegree : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) ha
  have h := coeff_derivative A m
  rw [hz,coeff_zero,← Nat.cast_add_one,hm] at h
  have z := (mul_eq_zero.mp h.symm).resolve_right fact
  have a0 : A = 0 := leadingCoeff_eq_zero.mp z
  exact ne (by simp [a0])

theorem small_pencil (na : A ≠ 0) (ha : A.natDegree < p) (hb : B.natDegree < p)
    (w : A * derivative B = derivative A * B) :
    ∃ c : ZMod p, B = C c * A := by
  by_cases bz : B = 0
  · exact ⟨0,by simp [bz]⟩
  obtain ⟨a,b,g,rel,rfl,rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors A na B
  have gn := left_ne_zero_of_mul na
  have da := (natDegree_le_of_dvd (dvd_mul_left a g) na).trans_lt ha
  have db := (natDegree_le_of_dvd (dvd_mul_left b g) bz).trans_lt hb
  have v : a * derivative b = derivative a * b := by
    apply mul_left_cancel₀ (pow_ne_zero 2 gn)
    rw [derivative_mul,derivative_mul] at w
    linear_combination w
  have a0 : derivative a = 0 := dvd_derivative_iff.mp
    (rel.dvd_of_dvd_mul_right (v ▸ dvd_mul_right a (derivative b)))
  have b0 : derivative b = 0 := dvd_derivative_iff.mp
    (rel.symm.dvd_of_dvd_mul_left (v.symm ▸ dvd_mul_left b (derivative a)))
  have ac := small_constant da a0
  have bc := small_constant db b0
  have pos : a.coeff 0 ≠ 0 := fun h => na (by rw [ac,h,map_zero,mul_zero])
  refine ⟨b.coeff 0 / a.coeff 0,?_⟩
  have he : C (b.coeff 0 / a.coeff 0) * a = b := by
    calc
      _ = C (b.coeff 0 / a.coeff 0) * C (a.coeff 0) := congrArg _ ac
      _ = b := by rw [← map_mul,div_mul_cancel₀ _ pos,← bc]
  rw [mul_left_comm,he]

assert_kernel_only small_constant
assert_kernel_only small_pencil
end Zakharov.Plane
