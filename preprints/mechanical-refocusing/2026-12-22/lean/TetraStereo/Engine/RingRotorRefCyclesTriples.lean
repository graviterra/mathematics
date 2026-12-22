import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesPairs

/-! # The required subset equations for 6 occurrences -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended

variable {z : Fin 6 → ℝ} {u : Finset (Fin 6) → ℝ}

theorem ModeSystem.r6012 (m : ModeSystem z u) :
    (0) -
      (z 3 * u {0,1,2,3} + z 4 * u {0,1,2,4} + z 5 * u {0,1,2,5}) = 1 - (3 : ℝ) := by
  have q := m.row {0,1,2} (by decide)
  rw [show ({0,1,2} : Finset (Fin 6))ᶜ = {3,4,5} by decide,
    show ({0,1,2} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,1,2} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,1,2} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 3 ({0,1,2} : Finset (Fin 6)) = {0,1,2,3} by decide,
      show insert 4 ({0,1,2} : Finset (Fin 6)) = {0,1,2,4} by decide,
      show insert 5 ({0,1,2} : Finset (Fin 6)) = {0,1,2,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6012

theorem ModeSystem.r6013 (m : ModeSystem z u) :
    (0) -
      (z 2 * u {0,1,2,3} + z 4 * u {0,1,3,4} + z 5 * u {0,1,3,5}) = 1 - (3 : ℝ) := by
  have q := m.row {0,1,3} (by decide)
  rw [show ({0,1,3} : Finset (Fin 6))ᶜ = {2,4,5} by decide,
    show ({0,1,3} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,1,3} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,1,3} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 2 ({0,1,3} : Finset (Fin 6)) = {0,1,2,3} by decide,
      show insert 4 ({0,1,3} : Finset (Fin 6)) = {0,1,3,4} by decide,
      show insert 5 ({0,1,3} : Finset (Fin 6)) = {0,1,3,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6013

theorem ModeSystem.r6023 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,2,3} + z 4 * u {0,2,3,4} + z 5 * u {0,2,3,5}) = 1 - (3 : ℝ) := by
  have q := m.row {0,2,3} (by decide)
  rw [show ({0,2,3} : Finset (Fin 6))ᶜ = {1,4,5} by decide,
    show ({0,2,3} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,2,3} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,2,3} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 1 ({0,2,3} : Finset (Fin 6)) = {0,1,2,3} by decide,
      show insert 4 ({0,2,3} : Finset (Fin 6)) = {0,2,3,4} by decide,
      show insert 5 ({0,2,3} : Finset (Fin 6)) = {0,2,3,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6023

theorem ModeSystem.r6123 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,2,3} + z 4 * u {1,2,3,4} + z 5 * u {1,2,3,5}) = 1 - (3 : ℝ) := by
  have q := m.row {1,2,3} (by decide)
  rw [show ({1,2,3} : Finset (Fin 6))ᶜ = {0,4,5} by decide,
    show ({1,2,3} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,2,3} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,2,3} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 4 ({1,2,3} : Finset (Fin 6)) = {1,2,3,4} by decide,
      show insert 5 ({1,2,3} : Finset (Fin 6)) = {1,2,3,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6123

theorem ModeSystem.r6014 (m : ModeSystem z u) :
    (0) -
      (z 2 * u {0,1,2,4} + z 3 * u {0,1,3,4} + z 5 * u {0,1,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {0,1,4} (by decide)
  rw [show ({0,1,4} : Finset (Fin 6))ᶜ = {2,3,5} by decide,
    show ({0,1,4} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,1,4} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,1,4} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 2 ({0,1,4} : Finset (Fin 6)) = {0,1,2,4} by decide,
      show insert 3 ({0,1,4} : Finset (Fin 6)) = {0,1,3,4} by decide,
      show insert 5 ({0,1,4} : Finset (Fin 6)) = {0,1,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6014

theorem ModeSystem.r6024 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,2,4} + z 3 * u {0,2,3,4} + z 5 * u {0,2,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {0,2,4} (by decide)
  rw [show ({0,2,4} : Finset (Fin 6))ᶜ = {1,3,5} by decide,
    show ({0,2,4} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,2,4} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,2,4} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 1 ({0,2,4} : Finset (Fin 6)) = {0,1,2,4} by decide,
      show insert 3 ({0,2,4} : Finset (Fin 6)) = {0,2,3,4} by decide,
      show insert 5 ({0,2,4} : Finset (Fin 6)) = {0,2,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6024

theorem ModeSystem.r6124 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,2,4} + z 3 * u {1,2,3,4} + z 5 * u {1,2,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {1,2,4} (by decide)
  rw [show ({1,2,4} : Finset (Fin 6))ᶜ = {0,3,5} by decide,
    show ({1,2,4} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,2,4} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,2,4} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 3 ({1,2,4} : Finset (Fin 6)) = {1,2,3,4} by decide,
      show insert 5 ({1,2,4} : Finset (Fin 6)) = {1,2,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6124

theorem ModeSystem.r6034 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,3,4} + z 2 * u {0,2,3,4} + z 5 * u {0,3,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {0,3,4} (by decide)
  rw [show ({0,3,4} : Finset (Fin 6))ᶜ = {1,2,5} by decide,
    show ({0,3,4} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,3,4} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,3,4} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 1 ({0,3,4} : Finset (Fin 6)) = {0,1,3,4} by decide,
      show insert 2 ({0,3,4} : Finset (Fin 6)) = {0,2,3,4} by decide,
      show insert 5 ({0,3,4} : Finset (Fin 6)) = {0,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6034

theorem ModeSystem.r6134 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,3,4} + z 2 * u {1,2,3,4} + z 5 * u {1,3,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {1,3,4} (by decide)
  rw [show ({1,3,4} : Finset (Fin 6))ᶜ = {0,2,5} by decide,
    show ({1,3,4} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,3,4} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,3,4} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 2 ({1,3,4} : Finset (Fin 6)) = {1,2,3,4} by decide,
      show insert 5 ({1,3,4} : Finset (Fin 6)) = {1,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6134

theorem ModeSystem.r6234 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,2,3,4} + z 1 * u {1,2,3,4} + z 5 * u {2,3,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {2,3,4} (by decide)
  rw [show ({2,3,4} : Finset (Fin 6))ᶜ = {0,1,5} by decide,
    show ({2,3,4} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({2,3,4} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({2,3,4} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 5 ({2,3,4} : Finset (Fin 6)) = {2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6234

theorem ModeSystem.r6015 (m : ModeSystem z u) :
    (0) -
      (z 2 * u {0,1,2,5} + z 3 * u {0,1,3,5} + z 4 * u {0,1,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {0,1,5} (by decide)
  rw [show ({0,1,5} : Finset (Fin 6))ᶜ = {2,3,4} by decide,
    show ({0,1,5} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,1,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,1,5} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 2 ({0,1,5} : Finset (Fin 6)) = {0,1,2,5} by decide,
      show insert 3 ({0,1,5} : Finset (Fin 6)) = {0,1,3,5} by decide,
      show insert 4 ({0,1,5} : Finset (Fin 6)) = {0,1,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6015

theorem ModeSystem.r6025 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,2,5} + z 3 * u {0,2,3,5} + z 4 * u {0,2,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {0,2,5} (by decide)
  rw [show ({0,2,5} : Finset (Fin 6))ᶜ = {1,3,4} by decide,
    show ({0,2,5} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,2,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,2,5} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 1 ({0,2,5} : Finset (Fin 6)) = {0,1,2,5} by decide,
      show insert 3 ({0,2,5} : Finset (Fin 6)) = {0,2,3,5} by decide,
      show insert 4 ({0,2,5} : Finset (Fin 6)) = {0,2,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6025

theorem ModeSystem.r6125 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,2,5} + z 3 * u {1,2,3,5} + z 4 * u {1,2,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {1,2,5} (by decide)
  rw [show ({1,2,5} : Finset (Fin 6))ᶜ = {0,3,4} by decide,
    show ({1,2,5} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,2,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,2,5} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 3 ({1,2,5} : Finset (Fin 6)) = {1,2,3,5} by decide,
      show insert 4 ({1,2,5} : Finset (Fin 6)) = {1,2,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6125

theorem ModeSystem.r6035 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,3,5} + z 2 * u {0,2,3,5} + z 4 * u {0,3,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {0,3,5} (by decide)
  rw [show ({0,3,5} : Finset (Fin 6))ᶜ = {1,2,4} by decide,
    show ({0,3,5} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,3,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,3,5} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 1 ({0,3,5} : Finset (Fin 6)) = {0,1,3,5} by decide,
      show insert 2 ({0,3,5} : Finset (Fin 6)) = {0,2,3,5} by decide,
      show insert 4 ({0,3,5} : Finset (Fin 6)) = {0,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6035

theorem ModeSystem.r6135 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,3,5} + z 2 * u {1,2,3,5} + z 4 * u {1,3,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {1,3,5} (by decide)
  rw [show ({1,3,5} : Finset (Fin 6))ᶜ = {0,2,4} by decide,
    show ({1,3,5} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,3,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,3,5} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 2 ({1,3,5} : Finset (Fin 6)) = {1,2,3,5} by decide,
      show insert 4 ({1,3,5} : Finset (Fin 6)) = {1,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6135

theorem ModeSystem.r6235 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,2,3,5} + z 1 * u {1,2,3,5} + z 4 * u {2,3,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {2,3,5} (by decide)
  rw [show ({2,3,5} : Finset (Fin 6))ᶜ = {0,1,4} by decide,
    show ({2,3,5} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({2,3,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({2,3,5} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 4 ({2,3,5} : Finset (Fin 6)) = {2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6235

theorem ModeSystem.r6045 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,4,5} + z 2 * u {0,2,4,5} + z 3 * u {0,3,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {0,4,5} (by decide)
  rw [show ({0,4,5} : Finset (Fin 6))ᶜ = {1,2,3} by decide,
    show ({0,4,5} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,4,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,4,5} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 1 ({0,4,5} : Finset (Fin 6)) = {0,1,4,5} by decide,
      show insert 2 ({0,4,5} : Finset (Fin 6)) = {0,2,4,5} by decide,
      show insert 3 ({0,4,5} : Finset (Fin 6)) = {0,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6045

theorem ModeSystem.r6145 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,4,5} + z 2 * u {1,2,4,5} + z 3 * u {1,3,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {1,4,5} (by decide)
  rw [show ({1,4,5} : Finset (Fin 6))ᶜ = {0,2,3} by decide,
    show ({1,4,5} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,4,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,4,5} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 2 ({1,4,5} : Finset (Fin 6)) = {1,2,4,5} by decide,
      show insert 3 ({1,4,5} : Finset (Fin 6)) = {1,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6145

theorem ModeSystem.r6245 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,2,4,5} + z 1 * u {1,2,4,5} + z 3 * u {2,3,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {2,4,5} (by decide)
  rw [show ({2,4,5} : Finset (Fin 6))ᶜ = {0,1,3} by decide,
    show ({2,4,5} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({2,4,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({2,4,5} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 3 ({2,4,5} : Finset (Fin 6)) = {2,3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6245

theorem ModeSystem.r6345 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,3,4,5} + z 1 * u {1,3,4,5} + z 2 * u {2,3,4,5}) = 1 - (3 : ℝ) := by
  have q := m.row {3,4,5} (by decide)
  rw [show ({3,4,5} : Finset (Fin 6))ᶜ = {0,1,2} by decide,
    show ({3,4,5} : Finset (Fin 6)).card = 3 by decide] at q
  rw [Finset.sum_eq_zero (s := ({3,4,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({3,4,5} : Finset (Fin 6)).card = 3 by decide]),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r6345

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended
end
