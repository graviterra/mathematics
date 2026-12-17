import TetraStereo.Combinatorics.UniversalStereo
import TetraStereo.Combinatorics.HexagonOrbitFrame
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Relative orientation from a calibrated cross-distance table -/
namespace TetraStereo.Combinatorics.UniversalStereo.Contrast
open HexagonStrip


open scoped InnerProductSpace
noncomputable section

abbrev Frame := Fin 4 → V
abbrev Data := Matrix (Fin 4) (Fin 4) ℝ
abbrev Reduced := Matrix (Fin 3) (Fin 3) ℝ

def vol (x : Fin 4 → V) := det (x 0 - x 3) (x 1 - x 3) (x 2 - x 3)

def distTable (x y : Fin 4 → V) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => ‖x i - y j‖^2

/-- Squared distances may contain separate additive offsets at the
sending and receiving positions. These offsets need not be known. -/
def biased (x y : Frame) (r c : Fin 4 → ℝ) : Data :=
  Matrix.of fun i j => distTable x y i j + r i + c j

def reduce : Data →ₗ[ℝ] Reduced where
  toFun D := Matrix.of fun i j =>
    (D i.castSucc 3 + D 3 j.castSucc - D i.castSucc j.castSucc - D 3 3)/2
  map_add' A B := by ext i j; simp; ring
  map_smul' a A := by ext i j; simp; ring

theorem entry (D : Data) (i j : Fin 3) :
    reduce D i j =
      (D i.castSucc 3 + D 3 j.castSucc - D i.castSucc j.castSucc - D 3 3)/2 := rfl

theorem calibrated (x y : Frame) (r c : Fin 4 → ℝ) :
    reduce (biased x y r c) = reduce (distTable x y) := by
  ext i j
  simp only [entry,biased,Matrix.of_apply]
  ring

theorem gram (x y : Frame) (i j : Fin 3) :
    reduce (distTable x y) i j =
      ⟪x i.castSucc - x 3, y j.castSucc - y 3⟫_ℝ := by
  simp only [entry,distTable,Matrix.of_apply,norm_sub_sq_real,inner_sub_left,inner_sub_right]
  ring

theorem product (x y : Frame) :
    (reduce (distTable x y)).det = vol x * vol y := by
  rw [Matrix.det_fin_three,vol,vol,HexagonOrbit.mixed_gram]
  simp only [gram, show (0 : Fin 3).castSucc = (0 : Fin 4) from rfl,
    show (1 : Fin 3).castSucc = (1 : Fin 4) from rfl,
    show (2 : Fin 3).castSucc = (2 : Fin 4) from rfl]
  ring

theorem biased_product (x y : Frame) (r c : Fin 4 → ℝ) :
    (reduce (biased x y r c)).det = vol x * vol y := by
  rw [calibrated,product]

/-- These nine entries are the entire quotient by additive per-site
offsets, even for arrays which have no geometric origin. -/
theorem same_iff (D F : Data) :
    reduce D = reduce F ↔ ∃ r c : Fin 4 → ℝ, ∀ i j, D i j = F i j + r i + c j := by
  constructor
  · intro eq
    refine ⟨fun i => D i 3 - F i 3, fun j => D 3 j - F 3 j - (D 3 3 - F 3 3), ?_⟩
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i
    · change D 3 j = F 3 j + (D 3 3 - F 3 3) + _
      ring
    refine Fin.lastCases ?_ (fun b => ?_) j
    · change D a.castSucc 3 = F a.castSucc 3 + _ + (D 3 3 - F 3 3 - (D 3 3 - F 3 3))
      ring
    have e := congrArg (fun M : Reduced => M a b) eq
    simp only [entry] at e
    linarith
  rintro ⟨r,c,h⟩
  ext i j
  simp only [entry,h]
  ring

end

assert_kernel_only calibrated
assert_kernel_only gram
assert_kernel_only product
assert_kernel_only biased_product
assert_kernel_only same_iff

end TetraStereo.Combinatorics.UniversalStereo.Contrast
