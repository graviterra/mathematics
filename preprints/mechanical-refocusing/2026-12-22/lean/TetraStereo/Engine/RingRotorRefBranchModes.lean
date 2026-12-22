import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefBranchNetwork

/-!
# The two relative modes and their common complement

The average of the two remote sites on each side evolves independently
of the change in the square. The half-sum and half-difference of their
two gaps are normalized modes with stiffnesses 3k − 2δ and 3k + 2δ.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Bipartite

open scoped InnerProductSpace
open Sum

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def gap (side : Fin 3 → Vertex) : Positions Y →L[ℝ] Y :=
  site (side 1) - site (side 2)

def plus : Positions Y →L[ℝ] Y :=
  (1/2 : ℝ) • (gap inl + gap inr)

def minus : Positions Y →L[ℝ] Y :=
  (1/2 : ℝ) • (gap inl - gap inr)

theorem gap_apply (side : Fin 3 → Vertex) (x : Positions Y) :
    gap side x = x (side 1) - x (side 2) := rfl

theorem plus_apply (x : Positions Y) :
    plus x = (1/2 : ℝ) • (gap inl x + gap inr x) := rfl

theorem minus_apply (x : Positions Y) :
    minus x = (1/2 : ℝ) • (gap inl x - gap inr x) := rfl

def row (s : Fin 3 → Vertex) (i : Fin 3) : Positions Y →L[ℝ] Y :=
  if i = 0 then site (s 0) else (1/2 : ℝ) • (site (s 1) + site (s 2))

/-- Leave the endpoints of the active bond fixed, and average the other
two coordinates within each part. -/
def average : Positions Y →L[ℝ] Positions Y :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Vertex => Y)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Sum.elim (row inl) (row inr)))

theorem average_left (x : Positions Y) (i : Fin 3) :
    average x (inl i) =
      if i = 0 then x (inl 0) else (1/2 : ℝ) • (x (inl 1) + x (inl 2)) := by
  change row inl i x = _
  by_cases h : i = 0 <;> rw [row] <;> simp only [h, ↓reduceIte] <;> rfl

theorem average_right (x : Positions Y) (i : Fin 3) :
    average x (inr i) =
      if i = 0 then x (inr 0) else (1/2 : ℝ) • (x (inr 1) + x (inr 2)) := by
  change row inr i x = _
  by_cases h : i = 0 <;> rw [row] <;> simp only [h, ↓reduceIte] <;> rfl

theorem coordinates {x z : Positions Y} (ha : average x = average z)
    (hp : plus x = plus z) (hm : minus x = minus z) : x = z := by
  apply PiLp.ext
  intro i
  apply ext_inner_left ℝ
  intro y
  have av := congrArg (fun v : Positions Y => ⟪y,v i⟫_ℝ) ha
  have p := congrArg (fun v : Y => ⟪y,v⟫_ℝ) hp
  have m := congrArg (fun v : Y => ⟪y,v⟫_ℝ) hm
  simp only [plus_apply,minus_apply,gap_apply,real_inner_smul_right,inner_add_right,
    inner_sub_right] at p m
  have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases i with i|i <;> rcases cases3 i with rfl|rfl|rfl <;>
    simp [average_left,average_right,real_inner_smul_right,inner_add_right,
      show (2 : Fin 3) ≠ 0 by decide] at av <;>
    linarith only [av,p,m]

variable [FiniteDimensional ℝ Y]

theorem left_gap (a : Stretch) (w : Weights) (x : Positions Y) :
    gap inl (field a w x) =
      (-(3*w.k)) • gap inl x + (2*w.δ) • gap inr x := by
  simp [gap_apply,left_force,Fin.sum_univ_three,bonds,Stretch.pull]
  module

theorem right_gap (a : Stretch) (w : Weights) (x : Positions Y) :
    gap inr (field a w x) =
      (-(3*w.k)) • gap inr x + (2*w.δ) • gap inl x := by
  simp [gap_apply,right_force,Fin.sum_univ_three,bonds,Stretch.pull]
  module

theorem plus_force (a : Stretch) (w : Weights) (x : Positions Y) :
    plus (field a w x) = (-(3*w.k - 2*w.δ)) • plus x := by
  rw [plus_apply,left_gap,right_gap,plus_apply]
  module

theorem minus_force (a : Stretch) (w : Weights) (x : Positions Y) :
    minus (field a w x) = (-(3*w.k + 2*w.δ)) • minus x := by
  rw [minus_apply,left_gap,right_gap,minus_apply]
  module

theorem average_force (a : Stretch) {p q : Weights} (h : p.k = q.k) (x : Positions Y) :
    average (field a p x) = field a q (average x) := by
  apply PiLp.ext
  rintro (i|i)
  · fin_cases i <;>
      simp [average_left,left_force,Fin.sum_univ_three,average_right,bonds,Stretch.pull,h] <;>
      module
  · fin_cases i <;>
      simp [average_right,right_force,Fin.sum_univ_three,average_left,bonds,Stretch.pull,h] <;>
      module

assert_kernel_only gap_apply
assert_kernel_only plus_apply
assert_kernel_only minus_apply
assert_kernel_only average_left
assert_kernel_only average_right
assert_kernel_only coordinates
assert_kernel_only left_gap
assert_kernel_only right_gap
assert_kernel_only plus_force
assert_kernel_only minus_force
assert_kernel_only average_force

end TetraStereo.Engine.RingSaddle.Passage.Bipartite
end
