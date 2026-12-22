import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefFifthMoment
import TetraStereo.Engine.RingRotorRefDelta

/-!
# The vertical differential annihilates every resonant direction at every launch
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {J : ι → X →L[ℝ] Y}
    {e f' : ι → Bond X Y} {I I' : Finset ι} {i : ι}
    {P : X →L[ℝ] X}

variable {j : ℕ} {s : ℝ} {S : X →L[ℝ] X}
    {N : ℝ → X → X} {W : Submodule ℝ X}

omit [FiniteDimensional ℝ X] in
theorem resonance_at_abs {t : ℝ} (r : Resonance A T L d k) (ht : t ∈ L) :
    Real.sin (k*|t|) = 0 := by
  rcases le_total 0 t with ha|ha
  · rw [abs_of_nonneg ha,r.times t ht]
  · rw [abs_of_nonpos ha,mul_neg,Real.sin_neg,r.times t ht,neg_zero]

theorem Refocus.Split.quiet_vertical (r : Split F U A T)
    (hl : h ∈ L) (hn : h ≠ 0) (hd : d ∈ quiet A T L)
    {t : ℝ} (ht : t ∈ L) (z : X × X) :
    verticalBlock r.complete |t| z d = 0 := by
  rcases z with ⟨x,p⟩
  let c := r.complete
  have eq : arrive c |t| x p d = fun _ => (c.atTime |t| (x,p)).1 := by
    funext a
    have h₁ := c.run (x,p+a • d)
    have h₂ := c.run (x,p)
    have hv := r.same_outside hl hn (G := F) (fun y => by simp) h₁ h₂
      (by simp [c.start]) (by simpa only [c.start,add_sub_cancel_left] using Submodule.smul_mem (quiet A T L) a hd) |t|
    apply quiet_ext r.symm hl hn hv.1
    intro e j he
    have read := (r.axis _ _ he).reads (resonance_at_abs he ht)
    rw [read _ _ h₁,read _ _ h₂,c.start,c.start]
  have ha := derivative_arrive c r.regular |t| x p d 0
  rw [eq,zero_smul,add_zero] at ha
  exact ha.unique (hasDerivAt_const _ _)

assert_kernel_only resonance_at_abs
assert_kernel_only Refocus.Split.quiet_vertical

end TetraStereo.Engine.RingSaddle.Passage
end
