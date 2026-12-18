import TetraStereo.Combinatorics.RareLaw
import TetraStereo.Combinatorics.RareBound
import TetraStereo.Combinatorics.RareRanks
import Mathlib.Tactic.FieldSimp

/-! Pass from actual three-cut rank pairings on a degree decomposition
to the analytic estimate. The exterior construction of these data is
given separately in RARE.md. -/
namespace Graviterra.RareModel
open Module RareRanks
noncomputable section

variable {V U W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

theorem counts (m t : ℕ) (hm : 14 ≤ m)
    (ht : t + ((m-1)^13 + 13*(m-1)^12) = m^13) :
    (↑((m-1)^12 : ℕ) : ℝ) / m^13 = 1/(m:ℝ) * (1-1/m)^12 ∧
    (t:ℝ) / m^13 = RareBound.tail (1/m) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have e : (t : ℝ) + (((m:ℝ)-1)^13 + 13*(m-1)^12) = m^13 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) ht
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at h
    exact h
  have y : 1 - 1/(m:ℝ) = (m-1)/m := by field_simp
  rw [RareBound.tail,y,div_pow,div_pow,Nat.cast_pow,Nat.cast_sub (show 1 ≤ m by omega),
    Nat.cast_one]
  constructor
  · field_simp
  field_simp
  linarith

/-- The ambient dimension is m^13. The score has high probability q
and variance q(1-q) before rescaling. -/
def scaled (m : ℕ) (F G : Chain V) :=
  cost F G / (m:ℝ)^13 / (RareBound.q (1/m) * (1-RareBound.q (1/m)))

theorem estimate (m : ℕ) (hm : 14 ≤ m)
    (ht : finrank ℚ U + ((m-1)^13 + 13*(m-1)^12) = m^13)
    (Z : Chain W) (F G : Chain V) (H I : Chain U)
    (j : Fin 3) (h : ∀ i, i ≠ j → F i = G i)
    (hs : (finrank ℚ (F j) ≤ (m-1)^12 ∧ finrank ℚ (G j) ≤ (m-1)^12) ∨
      (finrank ℚ V ≤ finrank ℚ (F j) + (m-1)^12 ∧
       finrank ℚ V ≤ finrank ℚ (G j) + (m-1)^12)) :
    scaled m (combine Z (combine F H)) (combine Z (combine G I)) ≤
      RareBound.bound (1/m) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs' : 1/(m:ℝ) ≤ 1/14 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
  have hh := (RareBound.variance (1/m) (by positivity) hs').1
  have a := numerator Z F G H I j _ h hs
  have c := counts _ _ hm ht
  unfold scaled RareBound.bound
  apply div_le_div_of_nonneg_right _ ((by positivity : 0 ≤ 2*(1/(m:ℝ))).trans hh)
  refine (div_le_div_of_nonneg_right a (by positivity : 0 ≤ (m:ℝ)^13)).trans ?_
  rw [add_div,mul_div_assoc,mul_div_assoc,c.1,c.2]
  exact le_of_eq (by ring)


/-- The high count on uniform strings produces exactly the score
probability used in the variance denominator. -/
theorem highRatio (m : ℕ) [NeZero m] :
    ((Finset.univ.filter fun f : Fin 4 → Fin m => RareLaw.isHigh f).card : ℝ) / m^4 =
      RareBound.q (1/m) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have h := congrArg (Nat.cast : ℕ → ℝ) (RareLaw.high_add m)
  push_cast [Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne m))] at h
  have y : 1 - 1/(m:ℝ) = (m-1)/m := by field_simp
  rw [RareBound.q,y,div_pow]
  field_simp
  linarith

theorem uniformComparison (m : ℕ) [NeZero m] (hm : 14 ≤ m)
    (ht : finrank ℚ U =
      (Finset.univ.filter fun f : Fin 13 → Fin m => 2 ≤ (RareLaw.occupied f).card).card)
    (Z : Chain W) (F G : Chain V) (H I : Chain U)
    (j : Fin 3) (h : ∀ i, i ≠ j → F i = G i)
    (hs : (finrank ℚ (F j) ≤ (m-1)^12 ∧ finrank ℚ (G j) ≤ (m-1)^12) ∨
      (finrank ℚ V ≤ finrank ℚ (F j) + (m-1)^12 ∧
       finrank ℚ V ≤ finrank ℚ (G j) + (m-1)^12)) :
    scaled m (combine Z (combine F H)) (combine Z (combine G I)) ≤ 1/2 + 351/m :=
  (estimate m hm (by rw [ht]; exact RareLaw.tail m) Z F G H I j h hs).trans
    (RareBound.rareBound m hm)

#print axioms counts
#print axioms estimate
#print axioms highRatio
#print axioms uniformComparison
end
end Graviterra.RareModel
