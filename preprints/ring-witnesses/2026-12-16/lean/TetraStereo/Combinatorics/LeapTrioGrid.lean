import TetraStereo.Combinatorics.UniversalRecoverNumeric

/-! # Small arithmetic checks on the two moment projections -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio

def floorNum (p k W : ℕ) :=
  let a := (W+k*(210/p)+1-29)/2
  (p-k)*a^2+k*(W-a)^2

def low (p k W : ℕ) := (floorNum p k W + k*(p-k)-1)/(k*(p-k))

def high (p j k W : ℕ) :=
  let r := 210/(p*j)*k
  let b := (W+29-k*(210/p))/2
  if p=3 ∧ j=7 ∧ k=1 ∧ W=43 then 437
  else min (r*(W+b)+b^2) (r*(W+b)+b*(210/j-r))

set_option maxRecDepth 8000
set_option maxHeartbeats 6500000

theorem two_grid :
    ∀ W ∈ List.range 106, feasible 2 1 W →
      5*high 2 5 1 W + 841 < W^2 + 76^2 := by decide +kernel

theorem three_grid :
    ∀ j ∈ ([5,7] : List ℕ), ∀ k ∈ List.range 3, 0 < k →
    ∀ l ∈ List.range j, 0 < l → ∀ W ∈ List.range 106,
      feasible 3 k W → feasible j l W →
      j*high 3 j k W + 841 < j*low j l W ∨ (j=7 ∧ k=1 ∧ l=1 ∧ W=41) := by
  decide +kernel

theorem five_grid :
    ∀ k ∈ List.range 5, 0 < k → ∀ l ∈ List.range 7, 0 < l →
    ∀ W ∈ List.range 106, feasible 5 k W → feasible 7 l W →
      5*high 7 5 l W < 5*low 5 k W ∧
      (7*high 5 7 k W + 5*high 7 5 l W < 7*low 7 l W + 5*low 5 k W ∨
       7*high 5 7 k W < 7*low 7 l W + (if W%2 = 0 then 140 else 280)) := by
  decide +kernel

/-- Equal parity forces a square difference divisible by four, and eight if odd.
Equal observations additionally force divisibility by five and seven. -/
theorem discrete :
    ∀ i ∈ List.range 30, ∀ j ∈ List.range 30, i%2=j%2 →
    i^2%5=j^2%5 → i^2%7=j^2%7 → j^2 < i^2 →
      j^2+(if i%2 = 0 then 140 else 280) ≤ i^2 := by decide +kernel

theorem endpoint :
    ∀ i ∈ List.range 30, ∀ j ∈ List.range 30, i%2=1 → j%2=1 →
    i^2%5=j^2%5 → i^2%7=j^2%7 → i^2+686 ≤ j^2 → i=1 ∧ j=29 := by decide +kernel

assert_kernel_only two_grid
assert_kernel_only three_grid
assert_kernel_only five_grid
assert_kernel_only discrete
assert_kernel_only endpoint
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
