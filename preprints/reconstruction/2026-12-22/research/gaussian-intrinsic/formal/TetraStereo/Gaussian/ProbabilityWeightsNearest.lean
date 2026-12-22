import TetraStereo.Gaussian.ProbabilityWeightsProjection

/-!
# Graviterra — best old total predictors and every tie

The old identity or doubling action is optimal for both rank
distance and normalized score errors. The larger weight determines
the unique nearest old total operator. At equal positive weights
the complete set of nearest total operators consists of the old
solutions of the quadratic identity.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear ScalarTable ScalarTerms
variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} {a b c d : ℝ}
  {D : Old (Space (gaussian I u hu))} {X Y : AddMonoid.End (Space (gaussian I u hu))}

local notation "S" => gaussian I u hu
local notation "W" => Space S
local notation "𝟙" => AddMonoidHom.id W
local notation "𝟚" => Gaussian.Cycle.twice W
local notation "U₀" => shear I u hu
open ScalarIteration
open Gaussian.Cycle (src dst equation_equal)

theorem weighted_id (D : Old W) : Weighted D 1 0 𝟙 := by
  intro J K L _ _ _ P _ i o k
  ring

theorem weighted_double (D : Old W) : Weighted D 0 1 𝟚 := by
  intro J K L _ _ _ P _ i o k
  ring

theorem weighted_shear (D : Old W) : Weighted D 0 0 U₀ := by
  intro J K L _ _ _ P _ i o k
  ring


variable [Module ℚ (Gaussian.V I u hu)] (s : Gaussian.Selection D)
  (x : Weighted D a b X) (y : Weighted D c d Y)
include s
include x
variable {F : AddMonoid.End W} (hf : D.has (ScalarTerms.graph F))

include hf in
theorem Weighted.old_lower : 1 - max a b ≤ distance F X := by
  obtain ⟨p,q,t⟩ := old_parts s hf
  have u : 0 ≤ rank (coincide 𝟙 F) := nonneg (ranks S) p
  have v : 0 ≤ rank (coincide 𝟚 F) := nonneg (ranks S) q
  have m : 0 ≤ max a b := le_max_of_le_left (x.triangle s).1
  rw [x.to_old s hf]
  refine sub_le_sub_left ?_ _
  apply (add_le_add (mul_le_mul_of_nonneg_right (le_max_left a b) u)
    (mul_le_mul_of_nonneg_right (le_max_right a b) v)).trans
  rw [← mul_add]
  exact mul_le_of_le_one_right m (by linarith only [t])

theorem Weighted.closest :
    IsLeast {r : ℝ | ∃ F : AddMonoid.End W, D.has (ScalarTerms.graph F) ∧
      distance F X = r} (1 - max a b) := by
  constructor
  · rcases le_total b a with h|h
    · rw [max_eq_left h]
      exact ⟨_,D.diag,(x.ordinary s).1⟩
    rw [max_eq_right h]
    exact ⟨_,Gaussian.Cycle.twice_old s.linear,(x.ordinary s).2⟩
  rintro _ ⟨F,old,rfl⟩
  exact x.old_lower s old

include hf in
theorem Weighted.accuracy_lower {ε : ℝ} (h : Accuracy D F X ε) : distance F X ≤ ε := by
  have e := h.2 hf src dst src
  rw [equation_equal,fixed_score,probe_cost,mul_one] at e
  rw [distance_coincide F X (s.ctx.inside hf) x.graph]
  exact (le_abs_self _).trans e

theorem Weighted.closest_accuracy :
    IsLeast {r : ℝ | ∃ F : AddMonoid.End W, D.has (ScalarTerms.graph F) ∧
      Accuracy D F X r} (1 - max a b) := by
  obtain ⟨p,q,r⟩ := x.triangle s
  constructor
  · rcases le_total b a with h|h
    · refine ⟨𝟙,D.diag,((weighted_id D).accuracy_iff s x).mpr ?_⟩
      rw [max_eq_left h,abs_of_nonneg (by linarith only [q,r] : 0 ≤ 1-a),
        zero_sub,abs_neg,abs_of_nonneg q]
      exact max_le le_rfl (by linarith only [r])
    refine ⟨𝟚,Gaussian.Cycle.twice_old s.linear,((weighted_double D).accuracy_iff s x).mpr ?_⟩
    rw [max_eq_right h,zero_sub,abs_neg,abs_of_nonneg p,
      abs_of_nonneg (by linarith only [p,r] : 0 ≤ 1-b)]
    exact max_le (by linarith only [r]) le_rfl
  rintro ε ⟨F,old,h⟩
  exact (x.old_lower s old).trans (x.accuracy_lower s old h)

include hf

theorem Weighted.strict_first (h : b < a) : distance F X = 1-a ↔ F = 𝟙 := by
  constructor
  · intro e
    obtain ⟨p,q,r⟩ := old_parts s hf
    have v : 0 ≤ rank (coincide 𝟚 F) := nonneg (ranks S) q
    have t := (x.excess s hf).1
    rw [e,sub_self] at t
    have z := (add_eq_zero_iff_of_nonneg
      (mul_nonneg (sub_nonneg.mpr h.le) (by linarith only [r,v] :
        0 ≤ 1-rank (coincide 𝟙 F)))
      (mul_nonneg (x.triangle s).2.1 r)).mp t.symm
    exact (coincide_full _ _ p).mp (sub_eq_zero.mp
      ((mul_eq_zero.mp z.1).resolve_left (sub_ne_zero.mpr h.ne'))).symm
  intro e
  exact e.symm ▸ (x.ordinary s).1

theorem Weighted.strict_second (h : a < b) : distance F X = 1-b ↔ F = 𝟚 := by
  constructor
  · intro e
    obtain ⟨p,q,r⟩ := old_parts s hf
    have v : 0 ≤ rank (coincide 𝟙 F) := nonneg (ranks S) p
    have t := (x.excess s hf).2
    rw [e,sub_self] at t
    have z := (add_eq_zero_iff_of_nonneg
      (mul_nonneg (sub_nonneg.mpr h.le) (by linarith only [r,v] :
        0 ≤ 1-rank (coincide 𝟚 F)))
      (mul_nonneg (x.triangle s).1 r)).mp t.symm
    exact (coincide_full _ _ q).mp (sub_eq_zero.mp
      ((mul_eq_zero.mp z.1).resolve_left (sub_ne_zero.mpr h.ne'))).symm
  intro e
  exact e.symm ▸ (x.ordinary s).2

theorem Weighted.tied (h : a = b) :
    distance F X = 1-a ↔ a = 0 ∨ ∀ v, quadratic F v := by
  obtain ⟨p,q,_⟩ := old_parts s hf
  have e := (x.excess s hf).1
  rw [← h,sub_self,zero_mul,zero_add] at e
  rw [← sub_eq_zero,e,mul_eq_zero,third_zero p q,not_exists]
  simp only [not_not]

#print axioms weighted_id
#print axioms weighted_double
#print axioms weighted_shear
#print axioms Weighted.old_lower
#print axioms Weighted.closest
#print axioms Weighted.accuracy_lower
#print axioms Weighted.closest_accuracy
#print axioms Weighted.strict_first
#print axioms Weighted.strict_second
#print axioms Weighted.tied

end Graviterra.ProbabilityMask
