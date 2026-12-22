import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesRows

/-! # The required subset equations for 6 occurrences -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended

variable {z : Fin 6 → ℝ} {u : Finset (Fin 6) → ℝ}

theorem ModeSystem.r601 (m : ModeSystem z u) :
    (0) -
      (z 2 * u {0,1,2} + z 3 * u {0,1,3} + z 4 * u {0,1,4} + z 5 * u {0,1,5}) = 1 - (2 : ℝ) := by
  have q := m.row {0,1} (by decide)
  rw [show ({0,1} : Finset (Fin 6))ᶜ = {2,3,4,5} by decide,
    show ({0,1} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,1} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,1} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 2 ({0,1} : Finset (Fin 6)) = {0,1,2} by decide,
      show insert 3 ({0,1} : Finset (Fin 6)) = {0,1,3} by decide,
      show insert 4 ({0,1} : Finset (Fin 6)) = {0,1,4} by decide,
      show insert 5 ({0,1} : Finset (Fin 6)) = {0,1,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r601

theorem ModeSystem.r602 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,2} + z 3 * u {0,2,3} + z 4 * u {0,2,4} + z 5 * u {0,2,5}) = 1 - (2 : ℝ) := by
  have q := m.row {0,2} (by decide)
  rw [show ({0,2} : Finset (Fin 6))ᶜ = {1,3,4,5} by decide,
    show ({0,2} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,2} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,2} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 1 ({0,2} : Finset (Fin 6)) = {0,1,2} by decide,
      show insert 3 ({0,2} : Finset (Fin 6)) = {0,2,3} by decide,
      show insert 4 ({0,2} : Finset (Fin 6)) = {0,2,4} by decide,
      show insert 5 ({0,2} : Finset (Fin 6)) = {0,2,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r602

theorem ModeSystem.r612 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,2} + z 3 * u {1,2,3} + z 4 * u {1,2,4} + z 5 * u {1,2,5}) = 1 - (2 : ℝ) := by
  have q := m.row {1,2} (by decide)
  rw [show ({1,2} : Finset (Fin 6))ᶜ = {0,3,4,5} by decide,
    show ({1,2} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,2} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,2} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 3 ({1,2} : Finset (Fin 6)) = {1,2,3} by decide,
      show insert 4 ({1,2} : Finset (Fin 6)) = {1,2,4} by decide,
      show insert 5 ({1,2} : Finset (Fin 6)) = {1,2,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r612

theorem ModeSystem.r603 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,3} + z 2 * u {0,2,3} + z 4 * u {0,3,4} + z 5 * u {0,3,5}) = 1 - (2 : ℝ) := by
  have q := m.row {0,3} (by decide)
  rw [show ({0,3} : Finset (Fin 6))ᶜ = {1,2,4,5} by decide,
    show ({0,3} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,3} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,3} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 1 ({0,3} : Finset (Fin 6)) = {0,1,3} by decide,
      show insert 2 ({0,3} : Finset (Fin 6)) = {0,2,3} by decide,
      show insert 4 ({0,3} : Finset (Fin 6)) = {0,3,4} by decide,
      show insert 5 ({0,3} : Finset (Fin 6)) = {0,3,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r603

theorem ModeSystem.r613 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,3} + z 2 * u {1,2,3} + z 4 * u {1,3,4} + z 5 * u {1,3,5}) = 1 - (2 : ℝ) := by
  have q := m.row {1,3} (by decide)
  rw [show ({1,3} : Finset (Fin 6))ᶜ = {0,2,4,5} by decide,
    show ({1,3} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,3} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,3} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 2 ({1,3} : Finset (Fin 6)) = {1,2,3} by decide,
      show insert 4 ({1,3} : Finset (Fin 6)) = {1,3,4} by decide,
      show insert 5 ({1,3} : Finset (Fin 6)) = {1,3,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r613

theorem ModeSystem.r623 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,2,3} + z 1 * u {1,2,3} + z 4 * u {2,3,4} + z 5 * u {2,3,5}) = 1 - (2 : ℝ) := by
  have q := m.row {2,3} (by decide)
  rw [show ({2,3} : Finset (Fin 6))ᶜ = {0,1,4,5} by decide,
    show ({2,3} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({2,3} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({2,3} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 4 ({2,3} : Finset (Fin 6)) = {2,3,4} by decide,
      show insert 5 ({2,3} : Finset (Fin 6)) = {2,3,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r623

theorem ModeSystem.r604 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,4} + z 2 * u {0,2,4} + z 3 * u {0,3,4} + z 5 * u {0,4,5}) = 1 - (2 : ℝ) := by
  have q := m.row {0,4} (by decide)
  rw [show ({0,4} : Finset (Fin 6))ᶜ = {1,2,3,5} by decide,
    show ({0,4} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,4} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,4} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 1 ({0,4} : Finset (Fin 6)) = {0,1,4} by decide,
      show insert 2 ({0,4} : Finset (Fin 6)) = {0,2,4} by decide,
      show insert 3 ({0,4} : Finset (Fin 6)) = {0,3,4} by decide,
      show insert 5 ({0,4} : Finset (Fin 6)) = {0,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r604

theorem ModeSystem.r614 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,4} + z 2 * u {1,2,4} + z 3 * u {1,3,4} + z 5 * u {1,4,5}) = 1 - (2 : ℝ) := by
  have q := m.row {1,4} (by decide)
  rw [show ({1,4} : Finset (Fin 6))ᶜ = {0,2,3,5} by decide,
    show ({1,4} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,4} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,4} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 2 ({1,4} : Finset (Fin 6)) = {1,2,4} by decide,
      show insert 3 ({1,4} : Finset (Fin 6)) = {1,3,4} by decide,
      show insert 5 ({1,4} : Finset (Fin 6)) = {1,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r614

theorem ModeSystem.r624 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,2,4} + z 1 * u {1,2,4} + z 3 * u {2,3,4} + z 5 * u {2,4,5}) = 1 - (2 : ℝ) := by
  have q := m.row {2,4} (by decide)
  rw [show ({2,4} : Finset (Fin 6))ᶜ = {0,1,3,5} by decide,
    show ({2,4} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({2,4} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({2,4} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 3 ({2,4} : Finset (Fin 6)) = {2,3,4} by decide,
      show insert 5 ({2,4} : Finset (Fin 6)) = {2,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r624

theorem ModeSystem.r634 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,3,4} + z 1 * u {1,3,4} + z 2 * u {2,3,4} + z 5 * u {3,4,5}) = 1 - (2 : ℝ) := by
  have q := m.row {3,4} (by decide)
  rw [show ({3,4} : Finset (Fin 6))ᶜ = {0,1,2,5} by decide,
    show ({3,4} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({3,4} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({3,4} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 5 ({3,4} : Finset (Fin 6)) = {3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r634

theorem ModeSystem.r605 (m : ModeSystem z u) :
    (0) -
      (z 1 * u {0,1,5} + z 2 * u {0,2,5} + z 3 * u {0,3,5} + z 4 * u {0,4,5}) = 1 - (2 : ℝ) := by
  have q := m.row {0,5} (by decide)
  rw [show ({0,5} : Finset (Fin 6))ᶜ = {1,2,3,4} by decide,
    show ({0,5} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({0,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({0,5} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 1 ({0,5} : Finset (Fin 6)) = {0,1,5} by decide,
      show insert 2 ({0,5} : Finset (Fin 6)) = {0,2,5} by decide,
      show insert 3 ({0,5} : Finset (Fin 6)) = {0,3,5} by decide,
      show insert 4 ({0,5} : Finset (Fin 6)) = {0,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r605

theorem ModeSystem.r615 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,1,5} + z 2 * u {1,2,5} + z 3 * u {1,3,5} + z 4 * u {1,4,5}) = 1 - (2 : ℝ) := by
  have q := m.row {1,5} (by decide)
  rw [show ({1,5} : Finset (Fin 6))ᶜ = {0,2,3,4} by decide,
    show ({1,5} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({1,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({1,5} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 2 ({1,5} : Finset (Fin 6)) = {1,2,5} by decide,
      show insert 3 ({1,5} : Finset (Fin 6)) = {1,3,5} by decide,
      show insert 4 ({1,5} : Finset (Fin 6)) = {1,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r615

theorem ModeSystem.r625 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,2,5} + z 1 * u {1,2,5} + z 3 * u {2,3,5} + z 4 * u {2,4,5}) = 1 - (2 : ℝ) := by
  have q := m.row {2,5} (by decide)
  rw [show ({2,5} : Finset (Fin 6))ᶜ = {0,1,3,4} by decide,
    show ({2,5} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({2,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({2,5} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 3 ({2,5} : Finset (Fin 6)) = {2,3,5} by decide,
      show insert 4 ({2,5} : Finset (Fin 6)) = {2,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r625

theorem ModeSystem.r635 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,3,5} + z 1 * u {1,3,5} + z 2 * u {2,3,5} + z 4 * u {3,4,5}) = 1 - (2 : ℝ) := by
  have q := m.row {3,5} (by decide)
  rw [show ({3,5} : Finset (Fin 6))ᶜ = {0,1,2,4} by decide,
    show ({3,5} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({3,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({3,5} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  rw [show insert 4 ({3,5} : Finset (Fin 6)) = {3,4,5} by decide] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r635

theorem ModeSystem.r645 (m : ModeSystem z u) :
    (0) -
      (z 0 * u {0,4,5} + z 1 * u {1,4,5} + z 2 * u {2,4,5} + z 3 * u {3,4,5}) = 1 - (2 : ℝ) := by
  have q := m.row {4,5} (by decide)
  rw [show ({4,5} : Finset (Fin 6))ᶜ = {0,1,2,3} by decide,
    show ({4,5} : Finset (Fin 6)).card = 2 by decide] at q
  rw [Finset.sum_eq_zero (s := ({4,5} : Finset (Fin 6))) (fun i hi => by
    rw [m.low _ (by rw [Finset.card_erase_of_mem hi,show ({4,5} : Finset (Fin 6)).card = 2 by decide]; norm_num),mul_zero])] at q
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton] at q
  push_cast at q
  simpa only [add_assoc] using q

assert_kernel_only ModeSystem.r645

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended
end
