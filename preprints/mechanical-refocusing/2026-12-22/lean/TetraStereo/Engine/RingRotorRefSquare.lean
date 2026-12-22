import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSquarePhase

/-!
# Ambiguity on the same labelled harmonic four-cycle

With all rest lengths zero, the full time-π phase map can stay fixed
when all four stiffnesses change, or when only one stiffness changes.
All weights are strictly positive. Neither example removes translations
or restricts the launch position or velocity.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.MassCycle.Square

open Real Refocus
open scoped InnerProductSpace

def pythagorean : Weights := ⟨9/2,8,9/2,by norm_num,by norm_num,by norm_num⟩
def ninefold : Weights := ⟨81/2,72,81/2,by norm_num,by norm_num,by norm_num⟩

def original : Weights := ⟨1/2,12,1/2,by norm_num,by norm_num,by norm_num⟩
def changed : Weights := ⟨33/2,12,1/2,by norm_num,by norm_num,by norm_num⟩

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {p q : Weights}

/-- The three positive frequencies are 3,4,5 and 9,12,15 respectively. -/
theorem ninefold_phase :
    (complete (Y := Y) pythagorean).atTime π = (complete ninefold).atTime π := by
  apply phase_of_blocks (σ := -1)
  · refine Or.inr ⟨1,fun y => ⟨?_,?_⟩⟩
    · apply even_sign y 4 <;> norm_num [pythagorean]
    · apply even_sign y 12 <;> norm_num [ninefold]
  · intro y
    apply odd_pair (a := 1) (b := -1) (c := 1) (d := 1) (by norm_num)
    · apply odd_sign y 3 <;> norm_num [pythagorean]
    · apply odd_sign y 5 <;> norm_num [pythagorean]
  · intro y
    apply odd_pair (a := 1) (b := -1) (c := 1) (d := 1) (by norm_num)
    · apply odd_sign y 9 <;> norm_num [ninefold]
    · apply odd_sign y 15 <;> norm_num [ninefold]

/-- Changing just edge 0 replaces the two odd-sector frequencies 1,5
by 3,7. The third frequency √24 is shared and need not resonate. -/
theorem single_phase :
    (complete (Y := Y) original).atTime π = (complete changed).atTime π := by
  apply phase_of_blocks (p := original) (q := changed) (σ := -1) (Or.inl rfl)
  · intro y
    apply odd_pair (a := 1) (b := -1) (c := 1) (d := 1) (by norm_num)
    · apply odd_sign y 1 <;> norm_num [original]
    · apply odd_sign y 5 <;> norm_num [original]
  · intro y
    apply odd_pair (a := 1) (b := -3) (c := 3) (d := 1) (by norm_num)
    · apply odd_sign y 3 <;> norm_num [changed]
    · apply odd_sign y 7 <;> norm_num [changed]

theorem same_reports (he : (complete (Y := Y) p).atTime π = (complete q).atTime π) :
    travel (field (Y := Y) p) {π} = travel (field q) {π} ∧
    observation (field (Y := Y) p) {π} = observation (field q) {π} := by
  have e := phase_travel (complete (Y := Y) p) (complete q) (regular p) (regular q)
    (L := {π}) (by simpa using he)
  exact ⟨e,by unfold observation; rw [e]⟩

theorem ninefold_weights (i : ZMod 4) :
    (bonds ninefold i).k = 9*(bonds pythagorean i).k := by
  simp only [bonds,pythagorean,ninefold]
  split_ifs <;> norm_num

theorem three_fixed (i : ZMod 4) (hi : i ≠ 0) : bonds original i = bonds changed i := by
  simp [bonds,original,changed,hi]

variable [Nontrivial Y]

theorem different (hne : p.a ≠ q.a) : field (Y := Y) p ≠ field q := by
  obtain ⟨y,hy⟩ := exists_ne (0:Y)
  let x : Positions 4 Y := WithLp.toLp 2 fun i => if i = 1 then y else 0
  have e (r : Weights) : coord y 0 (field r x) = r.a * ⟪y,y⟫_ℝ := by
    rw [component]
    simp [x,coord_apply,bonds,show (0:ZMod 4)-1 = 3 by decide,
      show (0:ZMod 4) ≠ 1 by decide,show (3:ZMod 4) ≠ 1 by decide]
  intro h
  apply hne
  apply mul_right_cancel₀ (inner_self_ne_zero.mpr hy : ⟪y,y⟫_ℝ ≠ 0)
  rw [← e p,← e q,h]

theorem all_edges :
    (∀ i, (bonds pythagorean i).rest = 0 ∧ (bonds ninefold i).rest = 0 ∧
      (bonds pythagorean i).k ≠ (bonds ninefold i).k ∧
      ((bonds pythagorean i).pull : Y → Y) ≠ (bonds ninefold i).pull) ∧
    field (Y := Y) pythagorean ≠ field ninefold ∧
    (complete (Y := Y) pythagorean).atTime π = (complete ninefold).atTime π ∧
    travel (field (Y := Y) pythagorean) {π} = travel (field ninefold) {π} ∧
    observation (field (Y := Y) pythagorean) {π} = observation (field ninefold) {π} := by
  refine ⟨fun i => ?_,different (by norm_num [pythagorean,ninefold]),ninefold_phase,
    same_reports ninefold_phase⟩
  have h : (bonds pythagorean i).k ≠ (bonds ninefold i).k := by
    rw [ninefold_weights]
    linarith only [(bonds pythagorean i).hk]
  exact ⟨rfl,rfl,h,fun e => h (Stretch.stiffness_eq e)⟩

/-- Three known edge laws and every time-π trajectory endpoint, including
its velocity, still leave the last stiffness ambiguous. -/
theorem one_edge :
    (∀ i, (bonds original i).rest = 0 ∧ (bonds changed i).rest = 0) ∧
    (∀ i, i ≠ 0 → bonds original i = bonds changed i) ∧
    (bonds original 0).k ≠ (bonds changed 0).k ∧
    ((bonds original 0).pull : Y → Y) ≠ (bonds changed 0).pull ∧
    field (Y := Y) original ≠ field changed ∧
    (complete (Y := Y) original).atTime π = (complete changed).atTime π ∧
    travel (field (Y := Y) original) {π} = travel (field changed) {π} ∧
    observation (field (Y := Y) original) {π} = observation (field changed) {π} := by
  have h : (bonds original 0).k ≠ (bonds changed 0).k := by
    norm_num [bonds,original,changed]
  exact ⟨fun _ => ⟨rfl,rfl⟩,three_fixed,h,fun e => h (Stretch.stiffness_eq e),
    different (by norm_num [original,changed]),single_phase,same_reports single_phase⟩

assert_kernel_only ninefold_phase
assert_kernel_only single_phase
assert_kernel_only same_reports
assert_kernel_only ninefold_weights
assert_kernel_only three_fixed
assert_kernel_only different
assert_kernel_only all_edges
assert_kernel_only one_edge

end TetraStereo.Engine.RingSaddle.Passage.MassCycle.Square
end
