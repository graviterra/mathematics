import TetraStereo.Combinatorics.LeapFixedResults
import TetraStereo.Combinatorics.LeapScheduleResults
import TetraStereo.Combinatorics.LeapEventSlope

/-! # The complete cost curve with no repeated positions -/
namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed

def lengths (d : ℕ) := {m : ℕ | ∃ L : Fin m → ℕ, Design 210 d L ∧
  Function.Injective L ∧ ∀ i, L i < 210}

theorem optimal {d : ℕ} (lo : 1 ≤ d) (hi : d ≤ 60) : IsLeast (lengths d) (cost d) := by
  refine ⟨Schedule.upper lo hi,?_⟩
  rintro m ⟨L,h,_⟩
  exact bound lo hi h

theorem possible_distance {d : ℕ} (lo : 1 ≤ d) : (lengths d).Nonempty ↔ d ≤ 60 := by
  refine ⟨?_,fun hi => ⟨_,(optimal lo hi).1⟩⟩
  rintro ⟨m,L,h,inj,r⟩
  have e := Eventual.lower top_210 h
  have j : Function.Injective (fun i => (⟨L i,r i⟩ : Fin 210)) :=
    fun _ _ eq => inj (congrArg Fin.val eq)
  have c := Fintype.card_le_of_injective _ j
  simp only [Fintype.card_fin] at c
  omega

theorem periodic {d : ℕ} (lo : 6 ≤ d) (hi : d ≤ 50) :
    cost (d+10) = cost d+35 := by
  have tab : ∀ i ∈ List.range 51, 6 ≤ i → cost (i+10) = cost i+35 := by decide +kernel
  exact tab d (List.mem_range.mpr (by omega)) lo

theorem errors {t : ℕ} (h : t ≤ 29) :
    IsLeast (lengths (2*t+1)) (cost (2*t+1)) := optimal (by omega) (by omega)

theorem error_step {t : ℕ} (l : 3 ≤ t) (u : t ≤ 24) :
    cost (2*(t+5)+1) = cost (2*t+1)+35 := by
  rw [show 2*(t+5)+1 = 2*t+1+10 by omega]
  exact periodic (by omega) (by omega)

assert_kernel_only optimal
assert_kernel_only possible_distance
assert_kernel_only periodic
assert_kernel_only errors
assert_kernel_only error_step
end TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed
