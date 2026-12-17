import TetraStereo.Combinatorics.UniversalMolJointOriented

/-!
# The least arithmetic field for the unscaled oriented coordinates

This divisibility concerns exact encodings able to recover all signed
volumes over their coefficient field. A verifier allowed to ignore
positive factors when testing signs can use a smaller field.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
open HexagonStrip Lens.Transport
open IntermediateField

variable {I : Type}

open Axis HexagonCage

def Carries (p : I → V) (F : IntermediateField ℚ ℝ) : Prop :=
  ∃ b : Word I ℝ, 0 < b.d ∧ 0 < b.h ∧ Written F b ∧ Proper p b.coords

def Generates (p : I → V) (t : ℝ) : Prop :=
  ∀ F : IntermediateField ℚ ℝ, t ∈ F ↔ Carries p F

theorem Generates.least {p : I → V} {t : ℝ} (g : Generates p t)
    (F : IntermediateField ℚ ℝ) : adjoin ℚ {t} ≤ F ↔ Carries p F := by
  rw [adjoin_le_iff,← g F,Set.singleton_subset_iff]
  rfl

theorem Generates.divides {p : I → V} {t : ℝ} (g : Generates p t)
    {F : IntermediateField ℚ ℝ} (h : Carries p F) :
    Module.finrank ℚ (adjoin ℚ {t}) ∣ Module.finrank ℚ F :=
  finrank_dvd_of_le_right ((g.least F).mpr h)

theorem Generates.lower {p : I → V} {t : ℝ} (g : Generates p t)
    {F : IntermediateField ℚ ℝ} [FiniteDimensional ℚ F] (h : Carries p F) :
    Module.finrank ℚ (adjoin ℚ {t}) ≤ Module.finrank ℚ F :=
  finrank_le_of_le_right ((g.least F).mpr h)

theorem optimal [Fintype I] (p : I → V) (inj : Function.Injective p)
    (alg : ∀ i j, IsAlgebraic ℚ (sqTable p i j)) :
    ∃ (v : ℝ) (w : I → ℕ), Marked p v ∧ (∀ i, 0 < w i) ∧
      IsAlgebraic ℚ (v + pool (sqTable p) w) ∧ Generates p (v + pool (sqTable p) w) := by
  obtain ⟨v,w,m,h,a,e⟩ := oriented p inj alg
  exact ⟨v,w,m,h,a,fun F => (e F).trans (written_iff F p).symm⟩

assert_kernel_only Generates.least
assert_kernel_only Generates.divides
assert_kernel_only Generates.lower
assert_kernel_only optimal
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Moment
