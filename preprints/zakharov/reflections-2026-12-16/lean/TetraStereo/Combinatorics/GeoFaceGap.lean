import TetraStereo.Combinatorics.GeoFaceBound

/-!
# The line tests alone do not imply the chart bound

This is a numerical chart, with no claim of realizability by a family.
It shows why the large-facet step cannot just be dropped.
-/
namespace Zakharov.Face

def uniform : Chart := ⟨fun _ => 1,fun _ _ => 2,fun _ => 4⟩
def uniformFace : Facet := ⟨1,2,2,1,2,4,2,2,2,1⟩

theorem uniform_size : uniform.size = 44 := by decide +kernel
theorem uniform_tests : uniformFace.tests = true := by decide +kernel
theorem uniform_mass : uniformFace.mass = 19 := by decide +kernel

theorem uniform_omitted : ¬ uniformFace.Listed := by
  intro h
  have hv : uniform.Valid := fun _ _ _ _ _ => ⟨uniform_tests,fun _ => h⟩
  have le := Chart.bound hv
  rw [uniform_size] at le
  omega

theorem line_gap : ∃ X : Chart, X.size = 44 ∧ ∀ a b c d, Distinct a b c d →
    (X.face a b c d).tests = true ∧ (X.face a b c d).mass = 19 ∧
      ¬ (X.face a b c d).Listed :=
  ⟨uniform,uniform_size,fun _ _ _ _ _ => ⟨uniform_tests,uniform_mass,uniform_omitted⟩⟩

assert_kernel_only line_gap
end Zakharov.Face
