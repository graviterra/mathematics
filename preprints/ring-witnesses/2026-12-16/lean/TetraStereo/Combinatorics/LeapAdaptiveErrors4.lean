import TetraStereo.Combinatorics.LeapAdaptiveFourH

/-! # A 26-site, four-error certificate -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive
set_option maxHeartbeats 12000000
set_option maxRecDepth 8000

private theorem check_next {f : List Bool → Bool} {n : ℕ} {xs : List Bool}
    (a : checkWords f n (true :: xs) = true)
    (b : checkWords f n (false :: xs) = true) :
    checkWords f (n+1) xs = true := by simp only [checkWords,a,b,Bool.and_self]

theorem errors4_size : depth errors4 = 26 ∧ legal 210 [] errors4 = true := by decide +kernel

theorem errors4_2 : check errors4 4 2 = true := by decide +kernel

theorem errors4_3 : check errors4 4 3 = true := by decide +kernel

theorem errors4_5 : check errors4 4 5 = true := by
  unfold check
  apply check_next <;> apply check_next <;> decide +kernel

theorem errors4_7 : check errors4 4 7 = true := by
  unfold check
  apply check_next <;> apply check_next <;> apply check_next <;> apply check_next <;> decide +kernel

theorem errors4_solves : solves errors4 4 := by
  apply sound
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact errors4_2
  · exact errors4_3
  · exact errors4_5
  · exact errors4_7

assert_kernel_only errors4_size
assert_kernel_only errors4_solves
end TetraStereo.Combinatorics.Universal.Recover.Adaptive
