import TetraStereo.Combinatorics.LeapReturnUnique

/-! # One contrasting edge suffices to detect and read every gate -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic
open Function Defect
open Choice Choice.Orbit Choice.Orbit.Exchange Choice.Orbit.Exchange.Bands
open Choice.Orbit.Exchange.Bands.UnitRing

variable {n : ℕ} [NeZero n] {w : ZMod n → Bool}

omit [NeZero n] in
theorem natural_walk (u c a b : ZMod n) (t : ℕ) :
    let v := move^[t] (launch a b)
    move^[t] (launch (u*a+c) (u*b+c)) =
      ⟨u*v.slow+c,u*v.fast+c,u*v.step,u*v.velocity⟩ := by
  simp only [walk_formula,tick_affine,Walk.mk.injEq]
  exact ⟨trivial,trivial,by ring,by ring⟩

theorem contrast_exists (h : Mixed w) : ∃ a, w a ≠ w (a+1) := by
  by_contra! no
  obtain ⟨p,⟨hp,_,_,s⟩,_⟩ := echo_period h
  have d := (s 1).mp ((echo_iff w 1).mpr (by simpa [Periodic] using fun a => (no a).symm))
  have := Nat.le_of_dvd (by decide : 0 < 1) d
  omega

theorem local_clock (h : Mixed w) (a : ZMod n) (t : ℕ) :
    let v := move^[t+1] (launch a (a+1))
    v.fast = v.slow ↔ Gate w (t+1) := by
  dsimp only
  rw [← sub_eq_zero,meeting,gate_iff h,← ZMod.natCast_eq_zero_iff]
  simp

theorem local_rotation (hn : 3 ≤ n) (m : MaximalReturn w) {a : ZMod n}
    (edge : w a ≠ w (a+1)) (t : ℕ) :
    let v := move^[t+1] (launch a (a+1))
    v.fast = v.slow →
      (w v.slow = w a ↔ Moves (marking n) (admissible n) (shape w 1) (step n ^ (t+1))) := by
  intro v hit
  rw [← echo_moves hn m.1]
  have g := (local_clock m.1 a t).mp hit
  have eq : v.slow = tick a (a+1) (t+1) := by simp only [v,walk_formula]
  rw [eq]
  refine ⟨fun k => ?_, fun e => e _ _ edge⟩
  exact (at_gate m g).1.resolve_right fun r => edge (k.symm.trans (r _ _ edge))

/-- For any mixed source, one launch sees the full power set exactly once. -/
theorem local_universal (h : Mixed w) :
    ∃ a, w a ≠ w (a+1) ∧ ∀ A : Finset ℕ, A ⊆ n.primeFactors →
      ∃! t : ℕ, t < n ∧
        (move^[t+1] (launch a (a+1))).fast = (move^[t+1] (launch a (a+1))).slow ∧
        (∀ p ∈ n.primeFactors, p ∈ A ↔ p ∣ t+1) := by
  obtain ⟨a,b⟩ := contrast_exists h
  refine ⟨a,b,fun A ha => ?_⟩
  simp only [local_clock h]
  exact one_question_one_tick h A ha

assert_kernel_only natural_walk
assert_kernel_only contrast_exists
assert_kernel_only local_clock
assert_kernel_only local_rotation
assert_kernel_only local_universal
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
