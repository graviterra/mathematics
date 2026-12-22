import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilitySmooth
import TetraStereo.Engine.RingRotorRefStabilityEntry

/-! # Mechanical mode pairs and the row of the new moment -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

structure Row (P : X →L[ℝ] X) where
  x : X
  z : X
  l : ℝ
  w : ℝ
  ex : P x = l • x
  ez : P z = w • z
  S : ℝ → ℝ
  C : ℝ → ℝ
  R : ℝ → ℝ
  B : ℝ → ℝ
  a : Motion (fun y => w*y) S C
  S0 : S 0 = 0
  C0 : C 0 = 1
  b : Motion (fun y => l*y) R B
  R0 : R 0 = 0
  B0 : B 0 = 1

namespace Row
variable (q : Row P)
def v (h : ℝ) := (q.S h • q.z,(-q.C h) • q.z)
def integral (h : ℝ) (j : ℕ) := ∫ t in (0:ℝ)..h, q.S (h-t)^2 * q.B t^(2*(j+1))
def weight (J : ι → X →L[ℝ] Y) (j : ℕ) (i : ι) := entry j (J i) q.x q.z
def scale (h : ℝ) (j : ℕ) := q.integral h j * coeff j
def matrix (J : ι → X →L[ℝ] Y) (h : ℝ) (j : ℕ) (i : ι) :=
  q.scale h j * q.weight J j i
def sample {F : X → X} (c : Complete F) (h : ℝ) (j : ℕ) :=
  read c h q.x q.z (q.v h) (2*(j+1))
def bias (J : ι → X →L[ℝ] Y) (h : ℝ) (j : ℕ) (M : Fin j → ι → ℝ) :=
  q.sample (complete P J j M) h j

omit [FiniteDimensional ℝ X] in
theorem nonzero (hh : 0 < h) (j : ℕ) : q.scale h j ≠ 0 := by
  have p : 0 < q.integral h j :=
    Radial.cross_positive hh q.a q.C0 (even_two_mul (j+1))
      (continuous_iff_continuousAt.mpr fun t => (q.b.velocity t).continuousAt) q.B0
  exact mul_ne_zero p.ne' (coeff_ne j)

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem positive (j : ℕ) (i : ι) : 0 ≤ q.weight J j i := by
  unfold weight entry
  positivity

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem strict (j : ℕ) (i : ι) (hx : J i q.x ≠ 0) (hz : J i q.z ≠ 0) :
    0 < q.weight J j i := by
  unfold weight entry
  have hx' := norm_pos_iff.mpr hx
  have hz' := norm_pos_iff.mpr hz
  positivity

theorem bounded (J : ι → X →L[ℝ] Y) (h : ℝ) (j : ℕ) (B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p r, ‖p‖ ≤ B → ‖r‖ ≤ B →
      |q.bias J h j p - q.bias J h j r| ≤ K*‖p-r‖ :=
  lip_read (aux_smooth P J j) (complete P J j) h q.x q.z (q.v h) _ B

end Row

assert_kernel_only Row.nonzero
assert_kernel_only Row.positive
assert_kernel_only Row.strict
assert_kernel_only Row.bounded
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
