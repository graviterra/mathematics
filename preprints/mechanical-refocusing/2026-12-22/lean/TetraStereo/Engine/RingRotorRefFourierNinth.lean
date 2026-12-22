import TetraStereo.Engine.RingRotorRefFourierSingle

/-!
# Exact ninth-order separation of the two examples at support cap one
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

open Endpoint Refocus MassCycle MassCycle.Square Sharp

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {y : Y} {p q : RingData} {r n : ℕ}

theorem ninth (hy : ‖y‖ = 1) :
    let f := posMap (Exchange.spec (Y := Y) 1) (2*π)
    let g := posMap (Exchange.spec (Y := Y) (-1)) (2*π)
    (¬ AtRest 6 (fderiv ℝ f) (fderiv ℝ g)) ∧ AtRest 8 f g ∧ ¬ AtRest 9 f g := by
  have e := Reading.distinguish (r := 1) (Exchange.analytic 1) (Exchange.analytic (-1))
    (hc := Exchange.spec 1) (hg := Exchange.spec (-1)) (original hy) (by norm_num)
  have a := position_at_rest (Y := Y) (single_agree 1) (single_balanced 1)
  unfold posMap at a
  rw [single_return,single_return] at a
  exact ⟨e.1,a,e.2⟩

theorem ninth_values (hy : ‖y‖ = 1) :
    let A₁ := (Exchange.spec 1).atTime (2*π)
    let A₂ := (Exchange.spec (-1)).atTime (2*π)
    Scaled 6 (fun s => obs y (fderiv ℝ (fun z => A₁ z - A₂ z) (s • A y,0) (0,A y)).1)
      (-669*π/34000) ∧
    Scaled 9 (fun s => obs y (A₁ (s • A y,0) - A₂ (s • A y,0)).1)
      (555039*π^2/1700000) := by
  have a := original hy
  rw [Reading,fifth.1,fifth.2] at a
  exact a

def unitAt (u : ℝ) (h : 0 < u) : Profile where
  nodes := {u}
  mass _ := 1
  pos := by simpa using h
  positive := by simp
  total := by simp

theorem unit_mom (u : ℝ) (h : 0 < u) (n : ℕ) : (unitAt u h).mom n = u^n := by
  simp [Profile.mom,ScaleMoments.moment,unitAt]

/-- First ring 1/4 and 7/4 on edges 1 and 3. Second ring 1 and 1. -/
def shifted : Grids 1 where
  E := unitAt (1/4) (by norm_num)
  O := unitAt 1 (by norm_num)
  TE := unitAt 1 (by norm_num)
  TO := unitAt (7/4) (by norm_num)
  e_card := by simp [unitAt]
  o_card := by simp [unitAt]
  te_card := by simp [unitAt]
  to_card := by simp [unitAt]
  eq := by intro j hj; have : j = 0 := (by omega); simp [this,unit_mom]
  teq := by intro j hj; have : j = 0 := (by omega); simp [this,unit_mom]
  balance := by norm_num [unit_mom]
  unequal := by norm_num [unit_mom]
  apart := by norm_num [unitAt]
  separate := by norm_num [unitAt]

theorem shifted_alpha : alpha (first shifted) (second shifted) 1 = 9 := by
  norm_num [alpha,first,second,shifted,unit_mom,coeff1]

theorem shifted_values (hy : ‖y‖ = 1) :
    Reading ((spec (first shifted)).atTime (2*π)) ((spec (second shifted)).atTime (2*π))
      (A y) (obs y) 2 9 := by
  rw [← shifted_alpha]
  exact (family hy shifted le_rfl).2.2.2

assert_kernel_only ninth
assert_kernel_only ninth_values
assert_kernel_only shifted_alpha
assert_kernel_only shifted_values
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
