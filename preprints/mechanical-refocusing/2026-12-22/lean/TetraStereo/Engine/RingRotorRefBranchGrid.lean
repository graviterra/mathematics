import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefBranchPhase
import TetraStereo.Engine.RingRotorRefStiffness

/-!
# Distinct stretch assignments with identical samples at every integer multiple

The rate r sets the time scale. Taking r = 1 makes the sampling interval π.
The active bond can have any prescribed stretch law and is unchanged.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Bipartite

open scoped InnerProductSpace
open Real Sum Refocus

def original {r : ℝ} (hr : r ≠ 0) : Weights where
  k := (1369/3)*r^2
  δ := 0
  hk := by positivity
  hp := by positivity
  hm := by rw [sub_zero]; positivity

def changed {r : ℝ} (hr : r ≠ 0) : Weights where
  k := (1369/3)*r^2
  δ := 420*r^2
  hk := by positivity
  hp := by positivity
  hm := by rw [← sub_mul]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero hr)

variable {r t : ℝ} {m : ℤ} {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] {a : Stretch} {w : Weights} {R : Positions Y →L[ℝ] Y}

theorem signed_grid (hr : r ≠ 0) (ht : r*t = m*π) (n : ℤ)
    (hn : (n:ℝ) ≠ 0) (ho : (-1:ℝ)^n = -1)
    (hf : ∀ x, R (field a w x) = (-((n*r)^2)) • R x) :
    Signed a w R t ((-1:ℝ)^m) := by
  have e : (n:ℝ)*r*t = ((n*m : ℤ) : ℝ)*π := by rw [mul_assoc,ht,Int.cast_mul,mul_assoc]
  apply signed (mul_ne_zero hn hr) _ _ hf
  · rw [e,sin_int_mul_pi]
  · rw [e,cos_int_mul_pi,zpow_mul,ho]

theorem grid_phase (a : Stretch) (hr : r ≠ 0) (ht : r*t = m*π) :
    (complete (Y := Y) a (original hr)).atTime t =
      (complete a (changed hr)).atTime t := by
  apply phase (p := original hr) (q := changed hr) (σ := (-1:ℝ)^m) (τ := (-1:ℝ)^m) rfl
  · apply signed_grid hr ht 37 (by norm_num) (by norm_num)
    intro x
    rw [plus_force]
    norm_num [original]
    module
  · apply signed_grid hr ht 37 (by norm_num) (by norm_num)
    intro x
    rw [minus_force]
    norm_num [original]
    module
  · apply signed_grid hr ht 23 (by norm_num) (by norm_num)
    intro x
    rw [plus_force]
    norm_num [changed]
    module
  · apply signed_grid hr ht 47 (by norm_num) (by norm_num)
    intro x
    rw [minus_force]
    norm_num [changed]
    module

theorem grid_reports (a : Stretch) (hr : r ≠ 0) {L : Set ℝ}
    (h : ∀ t ∈ L, ∃ m : ℤ, r*t = m*π) :
    travel (field (Y := Y) a (original hr)) L = travel (field a (changed hr)) L ∧
    observation (field (Y := Y) a (original hr)) L = observation (field a (changed hr)) L := by
  have e := phase_travel (complete (Y := Y) a (original hr)) (complete a (changed hr))
    (regular _ _) (regular _ _) (L := L) (fun t ht => (h t ht).elim fun _ hm => grid_phase a hr hm)
  exact ⟨e,by unfold observation; rw [e]⟩

theorem fixed (a : Stretch) (hr : r ≠ 0) (e : Edge) (he : e.1 = 0 ∨ e.2 = 0) :
    bonds a (original hr) e = bonds a (changed hr) e := by
  simp [bonds,he,original,changed]

theorem varied (a : Stretch) (hr : r ≠ 0) (e : Edge) (hi : e.1 ≠ 0) (hj : e.2 ≠ 0) :
    (bonds a (original hr) e).k ≠ (bonds a (changed hr) e).k := by
  have h : e ≠ (0,0) := fun he => hi (congrArg Prod.fst he)
  have hp : 0 < 420*r^2 := by positivity
  by_cases h' : e.1 = e.2 <;> simp [bonds,h,hi,hj,h',original,changed,hr]
  linarith only [hp]

variable [Nontrivial Y]

omit [FiniteDimensional ℝ Y] in
theorem varied_pull (a : Stretch) (hr : r ≠ 0) (e : Edge) (hi : e.1 ≠ 0) (hj : e.2 ≠ 0) :
    ((bonds a (original hr) e).pull : Y → Y) ≠ (bonds a (changed hr) e).pull :=
  fun he => varied a hr e hi hj (Stretch.stiffness_eq he)

theorem different (a : Stretch) (hr : r ≠ 0) :
    field (Y := Y) a (original hr) ≠ field a (changed hr) := by
  obtain ⟨y,hy⟩ := exists_ne (0:Y)
  let x := load (inr 1) y
  have l : gap inl x = 0 := by simp [x,gap_apply,load]
  have b : gap inr x = y := by simp [x,gap_apply,load]
  intro he
  have e := left_gap a (original hr) x
  rw [he,left_gap,l,b] at e
  simp [original,changed,hr,hy] at e

assert_kernel_only signed_grid
assert_kernel_only grid_phase
assert_kernel_only grid_reports
assert_kernel_only fixed
assert_kernel_only varied
assert_kernel_only varied_pull
assert_kernel_only different

end TetraStereo.Engine.RingSaddle.Passage.Bipartite
end
