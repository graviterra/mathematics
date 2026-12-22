import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesSystem

/-! # The required subset equations for 4 occurrences -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended

variable {z : Fin 4 → ℝ} {u : Finset (Fin 4) → ℝ}

theorem ModeSystem.r401 (m : ModeSystem z u) :
    (0) -
      (z 2 * u {0,1,2} + z 3 * u {0,1,3}) = 1 - (2 : ℝ) := by
  have q := m.row {0,1} (by decide)
  rw [show ({0,1} : Finset (Fin 4))ᶜ = {2,3} by decide,
    show ({0,1} : Finset (Fin 4)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,1} : Finset (Fin 4))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,1} : Finset (Fin 4)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 2 ({0,1} : Finset (Fin 4)) = {0,1,2} by decide,
      show insert 3 ({0,1} : Finset (Fin 4)) = {0,1,3} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r401

theorem ModeSystem.r402 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,2} + z 3 * u {0,2,3}) = 1 - (2 : ℝ) := by
  have q := m.row {0,2} (by decide)
  rw [show ({0,2} : Finset (Fin 4))ᶜ = {1,3} by decide,
    show ({0,2} : Finset (Fin 4)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,2} : Finset (Fin 4))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,2} : Finset (Fin 4)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 1 ({0,2} : Finset (Fin 4)) = {0,1,2} by decide,
      show insert 3 ({0,2} : Finset (Fin 4)) = {0,2,3} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r402

theorem ModeSystem.r412 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,2} + z 3 * u {1,2,3}) = 1 - (2 : ℝ) := by
  have q := m.row {1,2} (by decide)
  rw [show ({1,2} : Finset (Fin 4))ᶜ = {0,3} by decide,
    show ({1,2} : Finset (Fin 4)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,2} : Finset (Fin 4))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,2} : Finset (Fin 4)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 3 ({1,2} : Finset (Fin 4)) = {1,2,3} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r412

theorem ModeSystem.r4012 (m : ModeSystem z u) :
    (0) -
      (z 3 * u {0,1,2,3}) = 1 - (3 : ℝ) := by
  have q := m.row {0,1,2} (by decide)
  rw [show ({0,1,2} : Finset (Fin 4))ᶜ = {3} by decide,
    show ({0,1,2} : Finset (Fin 4)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,1,2} : Finset (Fin 4))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,1,2} : Finset (Fin 4)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_singleton] at q
  rw [show insert 3 ({0,1,2} : Finset (Fin 4)) = {0,1,2,3} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r4012

theorem ModeSystem.r403 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,3} + z 2 * u {0,2,3}) = 1 - (2 : ℝ) := by
  have q := m.row {0,3} (by decide)
  rw [show ({0,3} : Finset (Fin 4))ᶜ = {1,2} by decide,
    show ({0,3} : Finset (Fin 4)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,3} : Finset (Fin 4))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,3} : Finset (Fin 4)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 1 ({0,3} : Finset (Fin 4)) = {0,1,3} by decide,
      show insert 2 ({0,3} : Finset (Fin 4)) = {0,2,3} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r403

theorem ModeSystem.r413 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,3} + z 2 * u {1,2,3}) = 1 - (2 : ℝ) := by
  have q := m.row {1,3} (by decide)
  rw [show ({1,3} : Finset (Fin 4))ᶜ = {0,2} by decide,
    show ({1,3} : Finset (Fin 4)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,3} : Finset (Fin 4))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,3} : Finset (Fin 4)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 2 ({1,3} : Finset (Fin 4)) = {1,2,3} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r413

theorem ModeSystem.r4013 (m : ModeSystem z u) :
    (0) -
      (z 2 * u {0,1,2,3}) = 1 - (3 : ℝ) := by
  have q := m.row {0,1,3} (by decide)
  rw [show ({0,1,3} : Finset (Fin 4))ᶜ = {2} by decide,
    show ({0,1,3} : Finset (Fin 4)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,1,3} : Finset (Fin 4))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,1,3} : Finset (Fin 4)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_singleton] at q
  rw [show insert 2 ({0,1,3} : Finset (Fin 4)) = {0,1,2,3} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r4013

theorem ModeSystem.r423 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,2,3} + z 1 * u {1,2,3}) = 1 - (2 : ℝ) := by
  have q := m.row {2,3} (by decide)
  rw [show ({2,3} : Finset (Fin 4))ᶜ = {0,1} by decide,
    show ({2,3} : Finset (Fin 4)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({2,3} : Finset (Fin 4))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({2,3} : Finset (Fin 4)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r423

theorem ModeSystem.r4023 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,2,3}) = 1 - (3 : ℝ) := by
  have q := m.row {0,2,3} (by decide)
  rw [show ({0,2,3} : Finset (Fin 4))ᶜ = {1} by decide,
    show ({0,2,3} : Finset (Fin 4)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,2,3} : Finset (Fin 4))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,2,3} : Finset (Fin 4)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_singleton] at q
  rw [show insert 1 ({0,2,3} : Finset (Fin 4)) = {0,1,2,3} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r4023

theorem ModeSystem.r4123 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,2,3}) = 1 - (3 : ℝ) := by
  have q := m.row {1,2,3} (by decide)
  rw [show ({1,2,3} : Finset (Fin 4))ᶜ = {0} by decide,
    show ({1,2,3} : Finset (Fin 4)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,2,3} : Finset (Fin 4))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,2,3} : Finset (Fin 4)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_singleton] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r4123

theorem ModeSystem.r40123 (m : ModeSystem z u) :
    ((1-z 0) * u {1,2,3} + (1-z 1) * u {0,2,3} + (1-z 2) * u {0,1,3} + (1-z 3) * u {0,1,2}) -
      (0) = 1 - (4 : ℝ) := by
  have q := m.row {0,1,2,3} (by decide)
  rw [show ({0,1,2,3} : Finset (Fin 4))ᶜ = ∅ by decide,
    show ({0,1,2,3} : Finset (Fin 4)).card = 4 by decide] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton,Finset.sum_empty] at q
  rw [show ({0,1,2,3} : Finset (Fin 4)).erase 0 = {1,2,3} by decide,
      show ({0,1,2,3} : Finset (Fin 4)).erase 1 = {0,2,3} by decide,
      show ({0,1,2,3} : Finset (Fin 4)).erase 2 = {0,1,3} by decide,
      show ({0,1,2,3} : Finset (Fin 4)).erase 3 = {0,1,2} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r40123

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended
end
