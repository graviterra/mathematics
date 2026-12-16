import TetraStereo.Combinatorics.LeapScheduleRows10
import TetraStereo.Combinatorics.LeapScheduleRows20
import TetraStereo.Combinatorics.LeapScheduleRows30
import TetraStereo.Combinatorics.LeapScheduleRows40
import TetraStereo.Combinatorics.LeapScheduleRows50
import TetraStereo.Combinatorics.LeapScheduleRows60
import Mathlib.Tactic.IntervalCases

/-! # Distinct-site schedules on 210 sites, distances one through sixty -/
namespace TetraStereo.Combinatorics.Universal.Recover.Schedule

/-- The upper bound uses no repeated reading. Every site is in the first period
of the 210-site ring. The definition of Design permits repetitions in general. -/
theorem upper {d : ℕ} (lo : 1 ≤ d) (hi : d ≤ 60) :
    ∃ L : Fin (cost d) → ℕ, Reading.Design 210 d L ∧ Function.Injective L ∧ ∀ i, L i < 210 := by
  interval_cases d
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29
  · exact row30
  · exact row31
  · exact row32
  · exact row33
  · exact row34
  · exact row35
  · exact row36
  · exact row37
  · exact row38
  · exact row39
  · exact row40
  · exact row41
  · exact row42
  · exact row43
  · exact row44
  · exact row45
  · exact row46
  · exact row47
  · exact row48
  · exact row49
  · exact row50
  · exact row51
  · exact row52
  · exact row53
  · exact row54
  · exact row55
  · exact row56
  · exact row57
  · exact row58
  · exact row59
  · exact row60

assert_kernel_only upper
end TetraStereo.Combinatorics.Universal.Recover.Schedule
