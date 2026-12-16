import TetraStereo.Combinatorics.LeapGapCompare

/-! # Bounding the actual dot and cross products after integer scaling -/
namespace TetraStereo.Combinatorics.Gap
noncomputable section

def side (s : Bool) : ℤ := if s then 1 else -1

theorem side_abs (s : Bool) : |(side s:ℝ)| = 1 := by cases s <;> norm_num [side]

structure Axis where
  x : ℤ
  y : ℤ
  z : ℤ

namespace Axis
def dot (a b : Axis) : ℤ := a.x*b.x + a.y*b.y + a.z*b.z

def cross (a b : Axis) : Axis :=
  ⟨a.y*b.z-a.z*b.y,a.z*b.x-a.x*b.z,a.x*b.y-a.y*b.x⟩

def Cap (a : Axis) (H : ℝ) := |(a.x:ℝ)| ≤ H ∧ |(a.y:ℝ)| ≤ H ∧ |(a.z:ℝ)| ≤ H

variable {a b : Axis} {H K : ℝ}

private theorem term {x y : ℤ} (hx : |(x:ℝ)| ≤ H) (hy : |(y:ℝ)| ≤ K) :
    |((x*y : ℤ):ℝ)| ≤ H*K := by
  rw [Int.cast_mul,abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem minor {x y z w : ℤ} (hx : |(x:ℝ)| ≤ H) (hy : |(y:ℝ)| ≤ K)
    (hz : |(z:ℝ)| ≤ H) (hw : |(w:ℝ)| ≤ K) :
    |((x*y-z*w : ℤ):ℝ)| ≤ 2*(H*K) := by
  rw [Int.cast_sub,two_mul]
  exact (abs_sub _ _).trans (add_le_add (term hx hy) (term hz hw))

theorem Cap.cross (ha : a.Cap H) (hb : b.Cap K) :
    (a.cross b).Cap (2*(H*K)) :=
  ⟨minor ha.2.1 hb.2.2 ha.2.2 hb.2.1,minor ha.2.2 hb.1 ha.1 hb.2.2,
    minor ha.1 hb.2.1 ha.2.1 hb.1⟩

theorem Cap.dot (ha : a.Cap H) (hb : b.Cap K) :
    |(a.dot b:ℝ)| ≤ 3*(H*K) := by
  rw [Axis.dot,Int.cast_add,Int.cast_add,show 3*(H*K) = H*K + H*K + H*K by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    (term ha.1 hb.1) (term ha.2.1 hb.2.1))) (term ha.2.2 hb.2.2))

/-- Pairing with Y if the first coordinate is nonzero, otherwise with X. -/
def helper (a : Axis) : Axis :=
  if a.x ≠ 0 then ⟨-a.z,0,a.x⟩ else ⟨0,a.z,-a.y⟩

theorem Cap.helper (ha : a.Cap H) : a.helper.Cap H := by
  have hz := (abs_nonneg _).trans ha.1
  unfold Axis.helper
  split <;> simp [Cap,hz,ha.1,ha.2.1,ha.2.2]

end Axis

/-- A scaled boundary with a signed square-root offset. The moving
flag is reserved for positive carrier rows to be tightened. -/
structure Plane where
  n : Axis
  positive : Bool
  R : ℕ
  moving : Bool

def scale (H : ℝ) : ℝ := 32*H^4

theorem scale_ge {H : ℝ} (h : 1 ≤ H) : 1 ≤ scale H :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)

theorem le_scale {H : ℝ} (h : 1 ≤ H) : H ≤ scale H := by
  have e : H^1 ≤ H^4 := pow_le_pow_right₀ h (by decide)
  rw [pow_one] at e
  exact e.trans (le_mul_of_one_le_left (zero_le_one.trans (one_le_pow₀ h)) (by norm_num))

namespace Plane
variable {H : ℝ}

structure Bounded (a : Plane) (H : ℝ) : Prop where
  cap : a.n.Cap H
  height : (a.R:ℝ) + 1 ≤ H
  sign : a.moving = true → a.positive = true

def offset (a : Plane) (t : ℝ) := (a.R:ℝ) + if a.moving then t else 0
def helper (a : Plane) : Plane := ⟨a.n.helper,true,0,false⟩

variable {a : Plane}

theorem Bounded.helper (h : a.Bounded H) (hh : 1 ≤ H) : a.helper.Bounded H :=
  ⟨h.cap.helper,by simpa [Plane.helper] using hh,by simp [Plane.helper]⟩

theorem Bounded.offset (h : a.Bounded H) : Mass a.offset H := by
  have r : Mass (fun _ => (a.R:ℝ)) (a.R:ℝ) := by
    simpa using Mass.const (a.R:ℤ)
  unfold Plane.offset
  by_cases k : a.moving = true
  · simp only [if_pos k]
    exact (r.add Mass.ident).mono h.height
  simp only [if_neg k,add_zero]
  exact r.mono ((le_add_of_nonneg_right zero_le_one).trans h.height)

theorem offset_nonneg (a : Plane) {t : ℝ} (h : 0 ≤ t) : 0 ≤ a.offset t := by
  unfold offset
  split <;> positivity

end Plane
assert_kernel_only Axis.Cap.cross
assert_kernel_only Axis.Cap.dot
assert_kernel_only Plane.Bounded.offset
assert_kernel_only Plane.Bounded.helper
end
end TetraStereo.Combinatorics.Gap
