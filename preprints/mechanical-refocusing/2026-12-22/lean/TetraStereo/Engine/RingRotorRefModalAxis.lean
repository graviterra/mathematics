import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalFourth

/-! # Graphs on a fixed spatial axis and motion in a span of modes -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

variable {κ : Type} {d : κ → ι → ℝ} {S C : κ → ℝ → ℝ} {w : κ → ℝ} {v : κ → X}
    {y : ι → Y} {F G : X → X} {hc : Complete F} {hg : Complete G}
open Radial

/-- The graph case of the modal theorem uses scalar displacements on
one spatial axis. The axis may even be chosen separately on each edge. -/
structure Axes (J : ι → X →L[ℝ] Y) (P : X →L[ℝ] X) (v : κ → X)
    (w : κ → ℝ) (d : κ → ι → ℝ) (y : ι → Y) : Prop where
  mode : ∀ a, P (v a) = w a • v a
  unit : ∀ i, ‖y i‖ = 1
  edge : ∀ a i, J i (v a) = d a i • y i
  rank : FourthRank d

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem entry_axis (j : ℕ) (J : X →L[ℝ] Y) {x z : X} {a b : ℝ} {u : Y}
    (hx : J x = a • u) (hz : J z = b • u) (hu : ‖u‖ = 1) :
    entry j J x z = (2*(j:ℝ)+3) * b^2 * a^(2*(j+1)) := by
  simp only [entry,hx,hz,norm_smul,Real.norm_eq_abs,real_inner_smul_left,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one,sq_abs]
  ring

def Traced (J : ι → X →L[ℝ] Y) (y : ι → Y) (hc : Complete F) (u : ι → ℝ → ℝ) : Prop :=
  ∃ x, ∀ i t, J i (ray hc x 0 t) = u i t • y i

omit [FiniteDimensional ℝ Y] in
theorem Axes.modal_trace (ax : Axes J P v w d y) (wave : Waves w S C)
    (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (f0 : F 0 = 0) (df : fderiv ℝ F 0 = P)
    (a : κ) (i : ι) (t : ℝ) : J i (ray hc (v a) 0 t) = trace C d a i t • y i := by
  have ev : fderiv ℝ F 0 (v a) = w a • v a := df.symm ▸ ax.mode a
  rw [eigen_rest hc af f0 ev (wave.flow a) (wave.start a) (wave.velocity a),
    map_smul,ax.edge,smul_smul]
  rfl

omit [FiniteDimensional ℝ Y] in
theorem Axes.traced_cont (ax : Axes J P v w d y)
    (af : AnalyticOnNhd ℝ F univ) {u : ι → ℝ → ℝ} (hu : Traced J y hc u)
    (i : ι) : Continuous (u i) := by
  obtain ⟨x,e⟩ := hu
  have a : Continuous (fun t => ray hc x 0 t) :=
    (ray_cont hc af x).comp (continuous_const.prodMk continuous_id')
  have b := ((J i).continuous.comp a).inner (𝕜 := ℝ) (continuous_const (y := y i))
  simpa only [Function.comp_def,e,real_inner_smul_left,real_inner_self_eq_norm_sq,
    ax.unit,one_pow,mul_one] using b

omit [FiniteDimensional ℝ Y] in
theorem Axes.traced_step (ax : Axes J P v w d y) (wave : Waves w S C)
    (af : AnalyticOnNhd ℝ F univ) (f0 : F 0 = 0) (df : fderiv ℝ F 0 = P)
    {u : ι → ℝ → ℝ} (hu : Traced J y hc u) (k : κ) (s : ℝ) :
    Traced J y hc (fun i t => u i t + s * trace C d k i t) := by
  obtain ⟨x,hx⟩ := hu
  refine ⟨x+s • v k,fun i t => ?_⟩
  have e : ray hc (x+s • v k) 0 t = ray hc x 0 t + s • ray hc (v k) 0 t := by
    simp only [ray_zero,← map_smul,← map_add]
    simp [Prod.smul_mk,Prod.mk_add_mk]
  rw [e,map_add,map_smul,hx,ax.modal_trace wave hc af f0 df,smul_smul,add_smul]

assert_kernel_only entry_axis
assert_kernel_only Axes.modal_trace
assert_kernel_only Axes.traced_cont
assert_kernel_only Axes.traced_step
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
