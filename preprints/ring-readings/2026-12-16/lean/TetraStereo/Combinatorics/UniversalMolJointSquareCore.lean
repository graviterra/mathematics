import TetraStereo.KernelOnly
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

/-!
# Interior and boundary of the parameter square

We use the larger absolute coordinate as radius so that the radial
bounds remain valid all the way into the corners.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Square
open Set
abbrev Point := ℝ × ℝ
def box := Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1
def core := Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1

noncomputable def size (p : Point) := max |p.1| |p.2|

theorem mem_core (x : Point) : x ∈ core ↔ size x < 1 := by
  simp [size,core,abs_lt]

theorem mem_box (x : Point) : x ∈ box ↔ size x ≤ 1 := by
  simp only [size,box,mem_prod,mem_Icc,max_le_iff,abs_le]

theorem subset : core ⊆ box :=
  fun x h => (mem_box x).mpr ((mem_core x).mp h).le

theorem center : (0 : Point) ∈ core := by
  rw [mem_core]
  simp [size]

theorem scaled {x : Point} (bd : size x = 1) (a : ℝ) : size (a • x) = |a| := by
  simp only [size,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,
    ← mul_max_of_nonneg _ _ (abs_nonneg a)]
  rw [show max |x.1| |x.2| = 1 from bd,mul_one]

theorem inside {x : Point} (bd : size x = 1) {a : ℝ} (lo : -1 < a) (hi : a < 1) :
    a • x ∈ core := by
  rw [mem_core,scaled bd,abs_lt]
  exact ⟨lo,hi⟩

theorem outside {x : Point} (bd : size x = 1) {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1) :
    a • x ∈ box := by
  rw [mem_box,scaled bd,abs_of_nonneg lo]
  exact hi

theorem distinct {x y : Point} (a : size x = 1) (b : size y = 1)
    {r s : ℝ} (ne : |r| ≠ |s|) : r • x ≠ s • y := by
  intro eq
  exact ne ((scaled a r).symm.trans ((congrArg size eq).trans (scaled b s)))

theorem different {x : Point} (bd : size x = 1) {a b : ℝ} (ne : a ≠ b) :
    a • x ≠ b • x := by
  have nz : x ≠ 0 := by
    rintro rfl
    simp [size] at bd
  exact fun e => ne (smul_left_injective ℝ nz e)

assert_kernel_only mem_core
assert_kernel_only mem_box
assert_kernel_only scaled
assert_kernel_only distinct
assert_kernel_only different
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Square
