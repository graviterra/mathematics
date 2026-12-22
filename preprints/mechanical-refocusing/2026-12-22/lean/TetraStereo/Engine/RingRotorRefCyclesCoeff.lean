import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesEliminate

/-! # Inconsistency of the mode recurrence in degrees four and six -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended


/-- Average only over the first four entries. The last two are
distinguished even when numerically equal. -/
theorem ModeSystem.collapse {z : Fin 6 → ℝ} {U : Finset (Fin 6) → ℝ}
    (m : ModeSystem z U) (h1 : z 1 = z 0) (h2 : z 2 = z 0) (h3 : z 3 = z 0) : False := by
  have hs := m.hsum
  simp only [Fin.sum_univ_succ,Fin.succ_zero_eq_one] at hs
  apply final_certificate (m.hz 0).1 (m.hz 0).2 (m.hz 4).2 (m.hz 5).2
  · change 1 < z 0 + (z 1 + (z 2 + (z 3 + (z 4 + (z 5 + 0))))) at hs
    linarith
  · apply odd_certificate
      (X := (U {0,4,5} + U {1,4,5} + U {2,4,5} + U {3,4,5}) / 4)
      (Y := (U {0,1,4} + U {0,2,4} + U {1,2,4} + U {0,3,4} + U {1,3,4} + U {2,3,4}) / 6)
      (Z := (U {0,1,5} + U {0,2,5} + U {1,2,5} + U {0,3,5} + U {1,3,5} + U {2,3,5}) / 6)
      (D := (U {0,1,2} + U {0,1,3} + U {0,2,3} + U {1,2,3}) / 4)
      (v := (U {0,1,2,4,5} + U {0,1,3,4,5} + U {0,2,3,4,5} + U {1,2,3,4,5}) / 4)
      (w := (U {0,1,2,3,4}) / 1)
      (u := (U {0,1,2,3,5}) / 1) (m.hz 0).1 (m.hz 0).2
    · have r0 := m.r645
      simp only [h1,h2,h3] at r0
      linear_combination (r0) / 1
    · have r0 := m.r604
      have r1 := m.r614
      have r2 := m.r624
      have r3 := m.r634
      simp only [h1,h2,h3] at r0 r1 r2 r3
      linear_combination (r0 + r1 + r2 + r3) / 4
    · have r0 := m.r605
      have r1 := m.r615
      have r2 := m.r625
      have r3 := m.r635
      simp only [h1,h2,h3] at r0 r1 r2 r3
      linear_combination (r0 + r1 + r2 + r3) / 4
    · have r0 := m.r601
      have r1 := m.r602
      have r2 := m.r612
      have r3 := m.r603
      have r4 := m.r613
      have r5 := m.r623
      simp only [h1,h2,h3] at r0 r1 r2 r3 r4 r5
      linear_combination (r0 + r1 + r2 + r3 + r4 + r5) / 6
    · have r0 := m.r60145
      have r1 := m.r60245
      have r2 := m.r61245
      have r3 := m.r60345
      have r4 := m.r61345
      have r5 := m.r62345
      simp only [h1,h2,h3] at r0 r1 r2 r3 r4 r5
      linear_combination (r0 + r1 + r2 + r3 + r4 + r5) / 6
    · have r0 := m.r60124
      have r1 := m.r60134
      have r2 := m.r60234
      have r3 := m.r61234
      simp only [h1,h2,h3] at r0 r1 r2 r3
      linear_combination (r0 + r1 + r2 + r3) / 4
    · have r0 := m.r60125
      have r1 := m.r60135
      have r2 := m.r60235
      have r3 := m.r61235
      simp only [h1,h2,h3] at r0 r1 r2 r3
      linear_combination (r0 + r1 + r2 + r3) / 4
    · have r0 := m.r60123
      simp only [h1,h2,h3] at r0
      linear_combination (r0) / 1
    · have r0 := m.r6012345
      simp only [h1,h2,h3] at r0
      linear_combination (r0) / 1
  · apply even_certificate
      (R := (U {0,1,4,5} + U {0,2,4,5} + U {1,2,4,5} + U {0,3,4,5} + U {1,3,4,5} + U {2,3,4,5}) / 6)
      (M := (U {0,1,2,4} + U {0,1,3,4} + U {0,2,3,4} + U {1,2,3,4}) / 4)
      (N := (U {0,1,2,5} + U {0,1,3,5} + U {0,2,3,5} + U {1,2,3,5}) / 4)
      (F := (U {0,1,2,3}) / 1)
      (H := (U {0,1,2,3,4,5}) / 1)
    · have r0 := m.r6045
      have r1 := m.r6145
      have r2 := m.r6245
      have r3 := m.r6345
      simp only [h1,h2,h3] at r0 r1 r2 r3
      linear_combination (r0 + r1 + r2 + r3) / 4
    · have r0 := m.r6014
      have r1 := m.r6024
      have r2 := m.r6124
      have r3 := m.r6034
      have r4 := m.r6134
      have r5 := m.r6234
      simp only [h1,h2,h3] at r0 r1 r2 r3 r4 r5
      linear_combination (r0 + r1 + r2 + r3 + r4 + r5) / 6
    · have r0 := m.r6015
      have r1 := m.r6025
      have r2 := m.r6125
      have r3 := m.r6035
      have r4 := m.r6135
      have r5 := m.r6235
      simp only [h1,h2,h3] at r0 r1 r2 r3 r4 r5
      linear_combination (r0 + r1 + r2 + r3 + r4 + r5) / 6
    · have r0 := m.r6012
      have r1 := m.r6013
      have r2 := m.r6023
      have r3 := m.r6123
      simp only [h1,h2,h3] at r0 r1 r2 r3
      linear_combination (r0 + r1 + r2 + r3) / 4
    · have r0 := m.r601245
      have r1 := m.r601345
      have r2 := m.r602345
      have r3 := m.r612345
      simp only [h1,h2,h3] at r0 r1 r2 r3
      linear_combination (r0 + r1 + r2 + r3) / 4
    · have r0 := m.r601235
      simp only [h1,h2,h3] at r0
      linear_combination (r0) / 1
    · have r0 := m.r601234
      simp only [h1,h2,h3] at r0
      linear_combination (r0) / 1

/-- The nonzero integral branch is impossible at orders four and six. -/
theorem no_coeff {n : ℕ} (hn : n = 4 ∨ n = 6) (z : Fin n → ℝ) (u : Finset (Fin n) → ℝ)
    (hz : ∀ i, 0 < z i ∧ z i < 1) (hsum : 1 < ∑ i, z i) (low : ∀ I, I.card ≤ 2 → u I = 0)
    (recu : ∀ I : Finset (Fin n), I.Nonempty →
      (∑ i ∈ I, (1-z i) * u (I.erase i)) - (∑ i ∈ Iᶜ, z i * u (insert i I)) = 1 - (I.card : ℝ)) :
    False := by
  have m : ModeSystem z u := ⟨hz,hsum,low,recu⟩
  rcases hn with rfl|rfl
  · exact m.not_four
  exact (m.move (Tuple.sort z)).reduce (Tuple.monotone_sort z) ModeSystem.collapse

assert_kernel_only ModeSystem.collapse
assert_kernel_only no_coeff
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended
end
