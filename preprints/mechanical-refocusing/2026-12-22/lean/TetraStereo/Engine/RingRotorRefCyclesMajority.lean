import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesHigh

/-! # Four equal entries by an alternating sum -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended


theorem ModeSystem.not_four {z : Fin 4 → ℝ} {u : Finset (Fin 4) → ℝ}
    (m : ModeSystem z u) : False := by
  have ne : u {0,1,2,3} ≠ 0 := by
    intro h
    have q := m.r4123
    rw [h] at q
    linarith
  have a : z 1 = z 0 := mul_right_cancel₀ ne (by linarith only [m.r4023,m.r4123])
  have b : z 2 = z 0 := mul_right_cancel₀ ne (by linarith only [m.r4013,m.r4123])
  have c : z 3 = z 0 := mul_right_cancel₀ ne (by linarith only [m.r4012,m.r4123])
  have p := m.r401
  have q := m.r423
  have r := m.r40123
  simp only [a,b,c] at p q r
  let T := u {0,1,2} + u {0,1,3} + u {0,2,3} + u {1,2,3}
  have h : z 0 * T = 2 := by dsimp [T]; linarith only [p,q]
  have hp : 0 < T := pos_of_mul_pos_right (by rw [h]; norm_num : 0 < z 0 * T) (m.hz 0).1.le
  have ht := mul_pos (sub_pos.mpr (m.hz 0).2) hp
  dsimp [T] at ht
  linarith only [ht,r]

variable {z : Fin 6 → ℝ} {u : Finset (Fin 6) → ℝ}

/-- Fourth-order unknowns cancel in pairs after weighting each row by
the product on its own triple. No positivity or division is needed. -/
theorem ModeSystem.cube (m : ModeSystem z u) :
    z 0 = z 3 ∨ z 1 = z 4 ∨ z 2 = z 5 := by
  have h : (z 0-z 3)*(z 1-z 4)*(z 2-z 5) = 0 := by
    linear_combination
      (z 0*z 1*z 2/2) * m.r6012 - (z 0*z 1*z 5/2) * m.r6015 -
      (z 0*z 4*z 2/2) * m.r6024 + (z 0*z 4*z 5/2) * m.r6045 -
      (z 3*z 1*z 2/2) * m.r6123 + (z 3*z 1*z 5/2) * m.r6135 +
      (z 3*z 4*z 2/2) * m.r6234 - (z 3*z 4*z 5/2) * m.r6345
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using h

theorem ModeSystem.reduce (m : ModeSystem z u) (mo : Monotone z)
    (bad : ∀ {y : Fin 6 → ℝ} {v : Finset (Fin 6) → ℝ}, ModeSystem y v →
      y 1 = y 0 → y 2 = y 0 → y 3 = y 0 → False) : False := by
  have mid (i j k : Fin 6) (hi : i ≤ j) (hj : j ≤ k) (h : z i = z k) :
      z j = z i := le_antisymm ((mo hj).trans h.ge) (mo hi)
  rcases m.cube with h|h|h
  · exact bad m (mid 0 1 3 (by decide) (by decide) h) (mid 0 2 3 (by decide) (by decide) h) h.symm
  · apply bad (m.move (Equiv.swap 0 4))
    · change z 1 = z 4
      exact h
    · change z 2 = z 4
      exact (mid 1 2 4 (by decide) (by decide) h).trans h
    · change z 3 = z 4
      exact (mid 1 3 4 (by decide) (by decide) h).trans h
  apply bad (m.move ((Equiv.swap 0 5).trans (Equiv.swap 1 4)))
  · change z 4 = z 5
    exact (mid 2 4 5 (by decide) (by decide) h).trans h
  · change z 2 = z 5
    exact h
  · change z 3 = z 5
    exact (mid 2 3 5 (by decide) (by decide) h).trans h

assert_kernel_only ModeSystem.not_four
assert_kernel_only ModeSystem.cube
assert_kernel_only ModeSystem.reduce
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended
end
