import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMulti

/-! # Positive rational remainders for the inverse square root -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y}


/-- Two generators suffice for all successive divided differences.
Their positive cone is closed under the signed shift (f(0) - f(t))/t. -/
def y (t : ℝ) := (Real.sqrt (1+t))⁻¹
def h (t : ℝ) := (1 + Real.sqrt (1+t))⁻¹

inductive Cone : (ℝ → ℝ) → Prop
| root : Cone y
| half : Cone h
| add {f g} : Cone f → Cone g → Cone (fun t => f t + g t)
| mul {f g} : Cone f → Cone g → Cone (fun t => f t * g t)
| scale {f} (c : ℝ) : 0 < c → Cone f → Cone (fun t => c * f t)

theorem Cone.pos {f : ℝ → ℝ} (a : Cone f) {t : ℝ} (ht : 0 ≤ t) : 0 < f t := by
  induction a with
  | root => unfold y; positivity
  | half => unfold h; positivity
  | add _ _ i j => exact add_pos i j
  | mul _ _ i j => exact mul_pos i j
  | scale c hc _ i => exact mul_pos hc i

theorem Cone.shift {f : ℝ → ℝ} (a : Cone f) :
    ∃ g, Cone g ∧ ∀ t : ℝ, 0 ≤ t → f t = f 0 - t*g t := by
  induction a with
  | root =>
    refine ⟨_, Cone.root.mul Cone.half, fun t ht => ?_⟩
    have hs : 0 < Real.sqrt (1+t) := by positivity
    have he := Real.sq_sqrt (by positivity : 0 ≤ 1+t)
    simp only [y, h, add_zero, Real.sqrt_one, inv_one]
    field_simp
    nlinarith
  | half =>
    refine ⟨_, (Cone.half.mul Cone.half).scale (1/2) (by norm_num), fun t ht => ?_⟩
    have hs : 0 < Real.sqrt (1+t) := by positivity
    have he := Real.sq_sqrt (by positivity : 0 ≤ 1+t)
    simp only [h, add_zero, Real.sqrt_one]
    field_simp
    nlinarith
  | add a b i j =>
    obtain ⟨u,hu,eu⟩ := i
    obtain ⟨v,hv,ev⟩ := j
    refine ⟨_,hu.add hv, fun t ht => ?_⟩
    dsimp only
    rw [eu t ht,ev t ht]
    ring
  | @mul f g a b i j =>
    obtain ⟨u,hu,eu⟩ := i
    obtain ⟨v,hv,ev⟩ := j
    refine ⟨_,(hu.mul b).add (hv.scale (f 0) (a.pos le_rfl)), fun t ht => ?_⟩
    dsimp only
    rw [eu t ht,ev t ht]
    ring
  | scale c hc _ i =>
    obtain ⟨u,hu,eu⟩ := i
    refine ⟨_,hu.scale c hc, fun t ht => ?_⟩
    dsimp only
    rw [eu t ht]
    ring


omit [FiniteDimensional ℝ X] in
theorem Cone.smooth {f : ℝ → ℝ} (a : Cone f) {g : ℝ × X → ℝ}
    (hg : ContDiff ℝ 1 g) (hn : ∀ z, 0 ≤ g z) :
    ContDiff ℝ 1 (fun z => f (g z)) := by
  have hs : ContDiff ℝ 1 (fun z => Real.sqrt (1 + g z)) :=
    (contDiff_const.add hg).sqrt (fun z => by have := hn z; positivity)
  induction a with
  | root => exact hs.inv (fun z => by have := hn z; positivity)
  | half => exact (contDiff_const.add hs).inv (fun z => by positivity)
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j
  | scale c _ _ i => exact contDiff_const.mul i

def seq : ℕ → {f // Cone f}
| 0 => ⟨_,Cone.root.mul Cone.half⟩
| n+1 => ⟨_,(seq n).property.shift.choose_spec.1⟩

theorem seq_step (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (seq n).val t = (seq n).val 0 - t*(seq (n+1)).val t :=
  (seq n).property.shift.choose_spec.2 t ht

def coeff (n : ℕ) := (-1:ℝ)^(n+1) * (seq n).val 0

theorem coeff_ne (n : ℕ) : coeff n ≠ 0 :=
  mul_ne_zero (by simp) ((seq n).property.pos le_rfl).ne'

assert_kernel_only Cone.shift
assert_kernel_only seq_step
assert_kernel_only coeff_ne
end TetraStereo.Engine.RingSaddle.Passage.Multi
end

