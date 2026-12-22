import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesTriples

/-! # The required subset equations for 6 occurrences -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended

variable {z : Fin 6 → ℝ} {u : Finset (Fin 6) → ℝ}

theorem ModeSystem.r60123 (m : ModeSystem z u) :
    ((1-z 0) * u {1,2,3} + (1-z 1) * u {0,2,3} + (1-z 2) * u {0,1,3} + (1-z 3) * u {0,1,2}) -
      (z 4 * u {0,1,2,3,4} + z 5 * u {0,1,2,3,5}) = 1 - (4 : ℝ) := by
  have q := m.row {0,1,2,3} (by decide)
  rw [show ({0,1,2,3} : Finset (Fin 6))ᶜ = {4,5} by decide,
    show ({0,1,2,3} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,1,2,3} : Finset (Fin 6)).erase 0 = {1,2,3} by decide,
      show ({0,1,2,3} : Finset (Fin 6)).erase 1 = {0,2,3} by decide,
      show ({0,1,2,3} : Finset (Fin 6)).erase 2 = {0,1,3} by decide,
      show ({0,1,2,3} : Finset (Fin 6)).erase 3 = {0,1,2} by decide,
      show insert 4 ({0,1,2,3} : Finset (Fin 6)) = {0,1,2,3,4} by decide,
      show insert 5 ({0,1,2,3} : Finset (Fin 6)) = {0,1,2,3,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r60123

theorem ModeSystem.r60124 (m : ModeSystem z u) :
    ((1-z 0) * u {1,2,4} + (1-z 1) * u {0,2,4} + (1-z 2) * u {0,1,4} + (1-z 4) * u {0,1,2}) -
      (z 3 * u {0,1,2,3,4} + z 5 * u {0,1,2,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {0,1,2,4} (by decide)
  rw [show ({0,1,2,4} : Finset (Fin 6))ᶜ = {3,5} by decide,
    show ({0,1,2,4} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,1,2,4} : Finset (Fin 6)).erase 0 = {1,2,4} by decide,
      show ({0,1,2,4} : Finset (Fin 6)).erase 1 = {0,2,4} by decide,
      show ({0,1,2,4} : Finset (Fin 6)).erase 2 = {0,1,4} by decide,
      show ({0,1,2,4} : Finset (Fin 6)).erase 4 = {0,1,2} by decide,
      show insert 3 ({0,1,2,4} : Finset (Fin 6)) = {0,1,2,3,4} by decide,
      show insert 5 ({0,1,2,4} : Finset (Fin 6)) = {0,1,2,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r60124

theorem ModeSystem.r60134 (m : ModeSystem z u) :
    ((1-z 0) * u {1,3,4} + (1-z 1) * u {0,3,4} + (1-z 3) * u {0,1,4} + (1-z 4) * u {0,1,3}) -
      (z 2 * u {0,1,2,3,4} + z 5 * u {0,1,3,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {0,1,3,4} (by decide)
  rw [show ({0,1,3,4} : Finset (Fin 6))ᶜ = {2,5} by decide,
    show ({0,1,3,4} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,1,3,4} : Finset (Fin 6)).erase 0 = {1,3,4} by decide,
      show ({0,1,3,4} : Finset (Fin 6)).erase 1 = {0,3,4} by decide,
      show ({0,1,3,4} : Finset (Fin 6)).erase 3 = {0,1,4} by decide,
      show ({0,1,3,4} : Finset (Fin 6)).erase 4 = {0,1,3} by decide,
      show insert 2 ({0,1,3,4} : Finset (Fin 6)) = {0,1,2,3,4} by decide,
      show insert 5 ({0,1,3,4} : Finset (Fin 6)) = {0,1,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r60134

theorem ModeSystem.r60234 (m : ModeSystem z u) :
    ((1-z 0) * u {2,3,4} + (1-z 2) * u {0,3,4} + (1-z 3) * u {0,2,4} + (1-z 4) * u {0,2,3}) -
      (z 1 * u {0,1,2,3,4} + z 5 * u {0,2,3,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {0,2,3,4} (by decide)
  rw [show ({0,2,3,4} : Finset (Fin 6))ᶜ = {1,5} by decide,
    show ({0,2,3,4} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,2,3,4} : Finset (Fin 6)).erase 0 = {2,3,4} by decide,
      show ({0,2,3,4} : Finset (Fin 6)).erase 2 = {0,3,4} by decide,
      show ({0,2,3,4} : Finset (Fin 6)).erase 3 = {0,2,4} by decide,
      show ({0,2,3,4} : Finset (Fin 6)).erase 4 = {0,2,3} by decide,
      show insert 1 ({0,2,3,4} : Finset (Fin 6)) = {0,1,2,3,4} by decide,
      show insert 5 ({0,2,3,4} : Finset (Fin 6)) = {0,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r60234

theorem ModeSystem.r61234 (m : ModeSystem z u) :
    ((1-z 1) * u {2,3,4} + (1-z 2) * u {1,3,4} + (1-z 3) * u {1,2,4} + (1-z 4) * u {1,2,3}) -
      (z 0 * u {0,1,2,3,4} + z 5 * u {1,2,3,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {1,2,3,4} (by decide)
  rw [show ({1,2,3,4} : Finset (Fin 6))ᶜ = {0,5} by decide,
    show ({1,2,3,4} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({1,2,3,4} : Finset (Fin 6)).erase 1 = {2,3,4} by decide,
      show ({1,2,3,4} : Finset (Fin 6)).erase 2 = {1,3,4} by decide,
      show ({1,2,3,4} : Finset (Fin 6)).erase 3 = {1,2,4} by decide,
      show ({1,2,3,4} : Finset (Fin 6)).erase 4 = {1,2,3} by decide,
      show insert 5 ({1,2,3,4} : Finset (Fin 6)) = {1,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r61234

theorem ModeSystem.r601234 (m : ModeSystem z u) :
    ((1-z 0) * u {1,2,3,4} + (1-z 1) * u {0,2,3,4} + (1-z 2) * u {0,1,3,4} + (1-z 3) * u {0,1,2,4} + (1-z 4) * u {0,1,2,3}) -
      (z 5 * u {0,1,2,3,4,5}) = 1 - (5 : ℝ) := by
  have q := m.row {0,1,2,3,4} (by decide)
  rw [show ({0,1,2,3,4} : Finset (Fin 6))ᶜ = {5} by decide,
    show ({0,1,2,3,4} : Finset (Fin 6)).card = 5 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,1,2,3,4} : Finset (Fin 6)).erase 0 = {1,2,3,4} by decide,
      show ({0,1,2,3,4} : Finset (Fin 6)).erase 1 = {0,2,3,4} by decide,
      show ({0,1,2,3,4} : Finset (Fin 6)).erase 2 = {0,1,3,4} by decide,
      show ({0,1,2,3,4} : Finset (Fin 6)).erase 3 = {0,1,2,4} by decide,
      show ({0,1,2,3,4} : Finset (Fin 6)).erase 4 = {0,1,2,3} by decide,
      show insert 5 ({0,1,2,3,4} : Finset (Fin 6)) = {0,1,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r601234

theorem ModeSystem.r60125 (m : ModeSystem z u) :
    ((1-z 0) * u {1,2,5} + (1-z 1) * u {0,2,5} + (1-z 2) * u {0,1,5} + (1-z 5) * u {0,1,2}) -
      (z 3 * u {0,1,2,3,5} + z 4 * u {0,1,2,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {0,1,2,5} (by decide)
  rw [show ({0,1,2,5} : Finset (Fin 6))ᶜ = {3,4} by decide,
    show ({0,1,2,5} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,1,2,5} : Finset (Fin 6)).erase 0 = {1,2,5} by decide,
      show ({0,1,2,5} : Finset (Fin 6)).erase 1 = {0,2,5} by decide,
      show ({0,1,2,5} : Finset (Fin 6)).erase 2 = {0,1,5} by decide,
      show ({0,1,2,5} : Finset (Fin 6)).erase 5 = {0,1,2} by decide,
      show insert 3 ({0,1,2,5} : Finset (Fin 6)) = {0,1,2,3,5} by decide,
      show insert 4 ({0,1,2,5} : Finset (Fin 6)) = {0,1,2,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r60125

theorem ModeSystem.r60135 (m : ModeSystem z u) :
    ((1-z 0) * u {1,3,5} + (1-z 1) * u {0,3,5} + (1-z 3) * u {0,1,5} + (1-z 5) * u {0,1,3}) -
      (z 2 * u {0,1,2,3,5} + z 4 * u {0,1,3,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {0,1,3,5} (by decide)
  rw [show ({0,1,3,5} : Finset (Fin 6))ᶜ = {2,4} by decide,
    show ({0,1,3,5} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,1,3,5} : Finset (Fin 6)).erase 0 = {1,3,5} by decide,
      show ({0,1,3,5} : Finset (Fin 6)).erase 1 = {0,3,5} by decide,
      show ({0,1,3,5} : Finset (Fin 6)).erase 3 = {0,1,5} by decide,
      show ({0,1,3,5} : Finset (Fin 6)).erase 5 = {0,1,3} by decide,
      show insert 2 ({0,1,3,5} : Finset (Fin 6)) = {0,1,2,3,5} by decide,
      show insert 4 ({0,1,3,5} : Finset (Fin 6)) = {0,1,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r60135

theorem ModeSystem.r60235 (m : ModeSystem z u) :
    ((1-z 0) * u {2,3,5} + (1-z 2) * u {0,3,5} + (1-z 3) * u {0,2,5} + (1-z 5) * u {0,2,3}) -
      (z 1 * u {0,1,2,3,5} + z 4 * u {0,2,3,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {0,2,3,5} (by decide)
  rw [show ({0,2,3,5} : Finset (Fin 6))ᶜ = {1,4} by decide,
    show ({0,2,3,5} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,2,3,5} : Finset (Fin 6)).erase 0 = {2,3,5} by decide,
      show ({0,2,3,5} : Finset (Fin 6)).erase 2 = {0,3,5} by decide,
      show ({0,2,3,5} : Finset (Fin 6)).erase 3 = {0,2,5} by decide,
      show ({0,2,3,5} : Finset (Fin 6)).erase 5 = {0,2,3} by decide,
      show insert 1 ({0,2,3,5} : Finset (Fin 6)) = {0,1,2,3,5} by decide,
      show insert 4 ({0,2,3,5} : Finset (Fin 6)) = {0,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r60235

theorem ModeSystem.r61235 (m : ModeSystem z u) :
    ((1-z 1) * u {2,3,5} + (1-z 2) * u {1,3,5} + (1-z 3) * u {1,2,5} + (1-z 5) * u {1,2,3}) -
      (z 0 * u {0,1,2,3,5} + z 4 * u {1,2,3,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {1,2,3,5} (by decide)
  rw [show ({1,2,3,5} : Finset (Fin 6))ᶜ = {0,4} by decide,
    show ({1,2,3,5} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({1,2,3,5} : Finset (Fin 6)).erase 1 = {2,3,5} by decide,
      show ({1,2,3,5} : Finset (Fin 6)).erase 2 = {1,3,5} by decide,
      show ({1,2,3,5} : Finset (Fin 6)).erase 3 = {1,2,5} by decide,
      show ({1,2,3,5} : Finset (Fin 6)).erase 5 = {1,2,3} by decide,
      show insert 4 ({1,2,3,5} : Finset (Fin 6)) = {1,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r61235

theorem ModeSystem.r601235 (m : ModeSystem z u) :
    ((1-z 0) * u {1,2,3,5} + (1-z 1) * u {0,2,3,5} + (1-z 2) * u {0,1,3,5} + (1-z 3) * u {0,1,2,5} + (1-z 5) * u {0,1,2,3}) -
      (z 4 * u {0,1,2,3,4,5}) = 1 - (5 : ℝ) := by
  have q := m.row {0,1,2,3,5} (by decide)
  rw [show ({0,1,2,3,5} : Finset (Fin 6))ᶜ = {4} by decide,
    show ({0,1,2,3,5} : Finset (Fin 6)).card = 5 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,1,2,3,5} : Finset (Fin 6)).erase 0 = {1,2,3,5} by decide,
      show ({0,1,2,3,5} : Finset (Fin 6)).erase 1 = {0,2,3,5} by decide,
      show ({0,1,2,3,5} : Finset (Fin 6)).erase 2 = {0,1,3,5} by decide,
      show ({0,1,2,3,5} : Finset (Fin 6)).erase 3 = {0,1,2,5} by decide,
      show ({0,1,2,3,5} : Finset (Fin 6)).erase 5 = {0,1,2,3} by decide,
      show insert 4 ({0,1,2,3,5} : Finset (Fin 6)) = {0,1,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r601235

theorem ModeSystem.r60145 (m : ModeSystem z u) :
    ((1-z 0) * u {1,4,5} + (1-z 1) * u {0,4,5} + (1-z 4) * u {0,1,5} + (1-z 5) * u {0,1,4}) -
      (z 2 * u {0,1,2,4,5} + z 3 * u {0,1,3,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {0,1,4,5} (by decide)
  rw [show ({0,1,4,5} : Finset (Fin 6))ᶜ = {2,3} by decide,
    show ({0,1,4,5} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,1,4,5} : Finset (Fin 6)).erase 0 = {1,4,5} by decide,
      show ({0,1,4,5} : Finset (Fin 6)).erase 1 = {0,4,5} by decide,
      show ({0,1,4,5} : Finset (Fin 6)).erase 4 = {0,1,5} by decide,
      show ({0,1,4,5} : Finset (Fin 6)).erase 5 = {0,1,4} by decide,
      show insert 2 ({0,1,4,5} : Finset (Fin 6)) = {0,1,2,4,5} by decide,
      show insert 3 ({0,1,4,5} : Finset (Fin 6)) = {0,1,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r60145

theorem ModeSystem.r60245 (m : ModeSystem z u) :
    ((1-z 0) * u {2,4,5} + (1-z 2) * u {0,4,5} + (1-z 4) * u {0,2,5} + (1-z 5) * u {0,2,4}) -
      (z 1 * u {0,1,2,4,5} + z 3 * u {0,2,3,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {0,2,4,5} (by decide)
  rw [show ({0,2,4,5} : Finset (Fin 6))ᶜ = {1,3} by decide,
    show ({0,2,4,5} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,2,4,5} : Finset (Fin 6)).erase 0 = {2,4,5} by decide,
      show ({0,2,4,5} : Finset (Fin 6)).erase 2 = {0,4,5} by decide,
      show ({0,2,4,5} : Finset (Fin 6)).erase 4 = {0,2,5} by decide,
      show ({0,2,4,5} : Finset (Fin 6)).erase 5 = {0,2,4} by decide,
      show insert 1 ({0,2,4,5} : Finset (Fin 6)) = {0,1,2,4,5} by decide,
      show insert 3 ({0,2,4,5} : Finset (Fin 6)) = {0,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r60245

theorem ModeSystem.r61245 (m : ModeSystem z u) :
    ((1-z 1) * u {2,4,5} + (1-z 2) * u {1,4,5} + (1-z 4) * u {1,2,5} + (1-z 5) * u {1,2,4}) -
      (z 0 * u {0,1,2,4,5} + z 3 * u {1,2,3,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {1,2,4,5} (by decide)
  rw [show ({1,2,4,5} : Finset (Fin 6))ᶜ = {0,3} by decide,
    show ({1,2,4,5} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({1,2,4,5} : Finset (Fin 6)).erase 1 = {2,4,5} by decide,
      show ({1,2,4,5} : Finset (Fin 6)).erase 2 = {1,4,5} by decide,
      show ({1,2,4,5} : Finset (Fin 6)).erase 4 = {1,2,5} by decide,
      show ({1,2,4,5} : Finset (Fin 6)).erase 5 = {1,2,4} by decide,
      show insert 3 ({1,2,4,5} : Finset (Fin 6)) = {1,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r61245

theorem ModeSystem.r601245 (m : ModeSystem z u) :
    ((1-z 0) * u {1,2,4,5} + (1-z 1) * u {0,2,4,5} + (1-z 2) * u {0,1,4,5} + (1-z 4) * u {0,1,2,5} + (1-z 5) * u {0,1,2,4}) -
      (z 3 * u {0,1,2,3,4,5}) = 1 - (5 : ℝ) := by
  have q := m.row {0,1,2,4,5} (by decide)
  rw [show ({0,1,2,4,5} : Finset (Fin 6))ᶜ = {3} by decide,
    show ({0,1,2,4,5} : Finset (Fin 6)).card = 5 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,1,2,4,5} : Finset (Fin 6)).erase 0 = {1,2,4,5} by decide,
      show ({0,1,2,4,5} : Finset (Fin 6)).erase 1 = {0,2,4,5} by decide,
      show ({0,1,2,4,5} : Finset (Fin 6)).erase 2 = {0,1,4,5} by decide,
      show ({0,1,2,4,5} : Finset (Fin 6)).erase 4 = {0,1,2,5} by decide,
      show ({0,1,2,4,5} : Finset (Fin 6)).erase 5 = {0,1,2,4} by decide,
      show insert 3 ({0,1,2,4,5} : Finset (Fin 6)) = {0,1,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r601245

theorem ModeSystem.r60345 (m : ModeSystem z u) :
    ((1-z 0) * u {3,4,5} + (1-z 3) * u {0,4,5} + (1-z 4) * u {0,3,5} + (1-z 5) * u {0,3,4}) -
      (z 1 * u {0,1,3,4,5} + z 2 * u {0,2,3,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {0,3,4,5} (by decide)
  rw [show ({0,3,4,5} : Finset (Fin 6))ᶜ = {1,2} by decide,
    show ({0,3,4,5} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,3,4,5} : Finset (Fin 6)).erase 0 = {3,4,5} by decide,
      show ({0,3,4,5} : Finset (Fin 6)).erase 3 = {0,4,5} by decide,
      show ({0,3,4,5} : Finset (Fin 6)).erase 4 = {0,3,5} by decide,
      show ({0,3,4,5} : Finset (Fin 6)).erase 5 = {0,3,4} by decide,
      show insert 1 ({0,3,4,5} : Finset (Fin 6)) = {0,1,3,4,5} by decide,
      show insert 2 ({0,3,4,5} : Finset (Fin 6)) = {0,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r60345

theorem ModeSystem.r61345 (m : ModeSystem z u) :
    ((1-z 1) * u {3,4,5} + (1-z 3) * u {1,4,5} + (1-z 4) * u {1,3,5} + (1-z 5) * u {1,3,4}) -
      (z 0 * u {0,1,3,4,5} + z 2 * u {1,2,3,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {1,3,4,5} (by decide)
  rw [show ({1,3,4,5} : Finset (Fin 6))ᶜ = {0,2} by decide,
    show ({1,3,4,5} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({1,3,4,5} : Finset (Fin 6)).erase 1 = {3,4,5} by decide,
      show ({1,3,4,5} : Finset (Fin 6)).erase 3 = {1,4,5} by decide,
      show ({1,3,4,5} : Finset (Fin 6)).erase 4 = {1,3,5} by decide,
      show ({1,3,4,5} : Finset (Fin 6)).erase 5 = {1,3,4} by decide,
      show insert 2 ({1,3,4,5} : Finset (Fin 6)) = {1,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r61345

theorem ModeSystem.r601345 (m : ModeSystem z u) :
    ((1-z 0) * u {1,3,4,5} + (1-z 1) * u {0,3,4,5} + (1-z 3) * u {0,1,4,5} + (1-z 4) * u {0,1,3,5} + (1-z 5) * u {0,1,3,4}) -
      (z 2 * u {0,1,2,3,4,5}) = 1 - (5 : ℝ) := by
  have q := m.row {0,1,3,4,5} (by decide)
  rw [show ({0,1,3,4,5} : Finset (Fin 6))ᶜ = {2} by decide,
    show ({0,1,3,4,5} : Finset (Fin 6)).card = 5 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,1,3,4,5} : Finset (Fin 6)).erase 0 = {1,3,4,5} by decide,
      show ({0,1,3,4,5} : Finset (Fin 6)).erase 1 = {0,3,4,5} by decide,
      show ({0,1,3,4,5} : Finset (Fin 6)).erase 3 = {0,1,4,5} by decide,
      show ({0,1,3,4,5} : Finset (Fin 6)).erase 4 = {0,1,3,5} by decide,
      show ({0,1,3,4,5} : Finset (Fin 6)).erase 5 = {0,1,3,4} by decide,
      show insert 2 ({0,1,3,4,5} : Finset (Fin 6)) = {0,1,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r601345

theorem ModeSystem.r62345 (m : ModeSystem z u) :
    ((1-z 2) * u {3,4,5} + (1-z 3) * u {2,4,5} + (1-z 4) * u {2,3,5} + (1-z 5) * u {2,3,4}) -
      (z 0 * u {0,2,3,4,5} + z 1 * u {1,2,3,4,5}) = 1 - (4 : ℝ) := by
  have q := m.row {2,3,4,5} (by decide)
  rw [show ({2,3,4,5} : Finset (Fin 6))ᶜ = {0,1} by decide,
    show ({2,3,4,5} : Finset (Fin 6)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({2,3,4,5} : Finset (Fin 6)).erase 2 = {3,4,5} by decide,
      show ({2,3,4,5} : Finset (Fin 6)).erase 3 = {2,4,5} by decide,
      show ({2,3,4,5} : Finset (Fin 6)).erase 4 = {2,3,5} by decide,
      show ({2,3,4,5} : Finset (Fin 6)).erase 5 = {2,3,4} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r62345

theorem ModeSystem.r602345 (m : ModeSystem z u) :
    ((1-z 0) * u {2,3,4,5} + (1-z 2) * u {0,3,4,5} + (1-z 3) * u {0,2,4,5} + (1-z 4) * u {0,2,3,5} + (1-z 5) * u {0,2,3,4}) -
      (z 1 * u {0,1,2,3,4,5}) = 1 - (5 : ℝ) := by
  have q := m.row {0,2,3,4,5} (by decide)
  rw [show ({0,2,3,4,5} : Finset (Fin 6))ᶜ = {1} by decide,
    show ({0,2,3,4,5} : Finset (Fin 6)).card = 5 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({0,2,3,4,5} : Finset (Fin 6)).erase 0 = {2,3,4,5} by decide,
      show ({0,2,3,4,5} : Finset (Fin 6)).erase 2 = {0,3,4,5} by decide,
      show ({0,2,3,4,5} : Finset (Fin 6)).erase 3 = {0,2,4,5} by decide,
      show ({0,2,3,4,5} : Finset (Fin 6)).erase 4 = {0,2,3,5} by decide,
      show ({0,2,3,4,5} : Finset (Fin 6)).erase 5 = {0,2,3,4} by decide,
      show insert 1 ({0,2,3,4,5} : Finset (Fin 6)) = {0,1,2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r602345

theorem ModeSystem.r612345 (m : ModeSystem z u) :
    ((1-z 1) * u {2,3,4,5} + (1-z 2) * u {1,3,4,5} + (1-z 3) * u {1,2,4,5} + (1-z 4) * u {1,2,3,5} + (1-z 5) * u {1,2,3,4}) -
      (z 0 * u {0,1,2,3,4,5}) = 1 - (5 : ℝ) := by
  have q := m.row {1,2,3,4,5} (by decide)
  rw [show ({1,2,3,4,5} : Finset (Fin 6))ᶜ = {0} by decide,
    show ({1,2,3,4,5} : Finset (Fin 6)).card = 5 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show ({1,2,3,4,5} : Finset (Fin 6)).erase 1 = {2,3,4,5} by decide,
      show ({1,2,3,4,5} : Finset (Fin 6)).erase 2 = {1,3,4,5} by decide,
      show ({1,2,3,4,5} : Finset (Fin 6)).erase 3 = {1,2,4,5} by decide,
      show ({1,2,3,4,5} : Finset (Fin 6)).erase 4 = {1,2,3,5} by decide,
      show ({1,2,3,4,5} : Finset (Fin 6)).erase 5 = {1,2,3,4} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r612345

theorem ModeSystem.r6012345 (m : ModeSystem z u) :
    ((1-z 0) * u {1,2,3,4,5} + (1-z 1) * u {0,2,3,4,5} + (1-z 2) * u {0,1,3,4,5} + (1-z 3) * u {0,1,2,4,5} + (1-z 4) * u {0,1,2,3,5} + (1-z 5) * u {0,1,2,3,4}) -
      (0) = 1 - (6 : ℝ) := by
  have q := m.row {0,1,2,3,4,5} (by decide)
  rw [show ({0,1,2,3,4,5} : Finset (Fin 6))ᶜ = ∅ by decide,
    show ({0,1,2,3,4,5} : Finset (Fin 6)).card = 6 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty] at q
  rw [show ({0,1,2,3,4,5} : Finset (Fin 6)).erase 0 = {1,2,3,4,5} by decide,
      show ({0,1,2,3,4,5} : Finset (Fin 6)).erase 1 = {0,2,3,4,5} by decide,
      show ({0,1,2,3,4,5} : Finset (Fin 6)).erase 2 = {0,1,3,4,5} by decide,
      show ({0,1,2,3,4,5} : Finset (Fin 6)).erase 3 = {0,1,2,4,5} by decide,
      show ({0,1,2,3,4,5} : Finset (Fin 6)).erase 4 = {0,1,2,3,5} by decide,
      show ({0,1,2,3,4,5} : Finset (Fin 6)).erase 5 = {0,1,2,3,4} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6012345

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended
end
