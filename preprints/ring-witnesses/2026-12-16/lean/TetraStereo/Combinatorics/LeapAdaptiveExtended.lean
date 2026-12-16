import TetraStereo.Combinatorics.LeapAdaptiveLast
import TetraStereo.Combinatorics.LeapAdaptiveErrors2
import TetraStereo.Combinatorics.LeapAdaptiveErrors3
import TetraStereo.Combinatorics.LeapAdaptiveErrors4

/-! # Exact adaptive reading budgets through four arbitrary substitutions -/
namespace TetraStereo.Combinatorics.Universal.Recover.Adaptive

theorem least_2 : IsLeast (costs 2) 16 := by
  refine ⟨⟨errors2,errors2_size.2,as_readings errors2_solves,errors2_size.1⟩, ?_⟩
  rintro m ⟨t,_,h,rfl⟩
  exact last_bound h (by decide)

assert_kernel_only least_2

theorem least_3 : IsLeast (costs 3) 21 := by
  refine ⟨⟨errors3,errors3_size.2,as_readings errors3_solves,errors3_size.1⟩, ?_⟩
  rintro m ⟨t,_,h,rfl⟩
  exact last_bound h (by decide)

assert_kernel_only least_3

theorem least_4 : IsLeast (costs 4) 26 := by
  refine ⟨⟨errors4,errors4_size.2,as_readings errors4_solves,errors4_size.1⟩, ?_⟩
  rintro m ⟨t,_,h,rfl⟩
  exact last_bound h (by decide)

assert_kernel_only least_4

theorem first_five :
    IsLeast (costs 0) 5 ∧ IsLeast (costs 1) 10 ∧ IsLeast (costs 2) 16 ∧
    IsLeast (costs 3) 21 ∧ IsLeast (costs 4) 26 :=
  ⟨least_clean,least_tolerant,least_2,least_3,least_4⟩

assert_kernel_only first_five
end TetraStereo.Combinatorics.Universal.Recover.Adaptive
