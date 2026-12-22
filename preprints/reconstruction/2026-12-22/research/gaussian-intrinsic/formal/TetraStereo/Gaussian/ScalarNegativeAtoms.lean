import TetraStereo.Gaussian.ScalarNegativeProfiles

/-!
# Graviterra — exact measures witnessing directional asymmetry

The atom of mass two fifths moves from degree four to degree two.
Both measures have total mass one. The example has no missing mass
in either direction.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle.Fork

open Set Function Hat ScalarTerms ScalarTable ScalarIteration MeasureTheory
open scoped ENNReal

def atoms (m : ℝ) : Measure ℝ :=
  ENNReal.ofReal (3/5) • Measure.dirac 1 + ENNReal.ofReal (2/5) • Measure.dirac m

theorem atoms_total (m : ℝ) : atoms m univ = 1 := by
  have a : 0 ≤ (3:ℝ)/5 := by norm_num
  have b : 0 ≤ (2:ℝ)/5 := by norm_num
  rw [atoms,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_univ (1:ℝ)),Measure.dirac_apply_of_mem (mem_univ m),
    smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add a b,
    show (3:ℝ)/5 + 2/5 = 1 by norm_num,ENNReal.ofReal_one]

theorem atoms_shape {m : ℝ} (h : 1 ≤ m) : RealDegree.Represents (atoms m) (shape m) := by
  refine ⟨?_,(atoms_total _).le,?_⟩
  · have a : (1:ℝ) ∉ Iio (1:ℝ) := by simp
    have b : m ∉ Iio (1:ℝ) := h.not_gt
    simp only [atoms,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply,
      indicator_of_notMem a,indicator_of_notMem b,smul_zero,zero_add]
  intro q
  have t (a d : ℝ) : Integrable (fun x => max (q-x) 0)
      (ENNReal.ofReal a • Measure.dirac d) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [shape,atoms,integral_add_measure (t _ _) (t _ _),integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/5),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2/5),smul_eq_mul,smul_eq_mul]

variable (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ Filter.atTop)
  [Module ℚ (V Five u hu)]

theorem measures :
    History.law (tests u hu).completed (candidate u hu) (tests u hu).inside
      (tests u hu).closed (candidate_keeps u hu) = atoms 4 ∧
    Negative.law (tests u hu).inside (tests u hu).closed (tests u hu).linear
      (candidate_graph u hu) (candidate_keeps u hu) = atoms 2 := by
  have a := History.real_law (tests u hu).inside (tests u hu).closed (candidate_keeps u hu)
  have b := Negative.real_law (tests u hu).inside (tests u hu).closed (tests u hu).linear
    (candidate_graph u hu) (candidate_keeps u hu)
  rw [column_profile] at a
  rw [row_profile] at b
  exact ⟨a.unique (atoms_shape (by norm_num)),b.unique (atoms_shape (by norm_num))⟩

#print axioms atoms_total
#print axioms atoms_shape
#print axioms measures

end Graviterra.Gaussian.Cycle.Fork
end
