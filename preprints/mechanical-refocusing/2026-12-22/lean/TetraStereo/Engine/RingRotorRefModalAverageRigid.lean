import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAverageCoefficient

/-! # Global analytic rigidity from independent modal reflections -/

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

namespace Average
open MvPolynomial Radial
variable {κ : Type} {p : MvPolynomial κ ℝ} {C : κ → ℝ → ℝ}
variable {F : X → X} {A : X →L[ℝ] X} {D : ℝ → X → X} {m : ℕ}
    {y v q b : ℝ → X} {x : X} {hc : Complete F}
open Fourier
variable {G B : X → X} {V : X → ℝ}
variable [Fintype κ] {w : κ → ℝ}
variable [DecidableEq κ] {Z : X → κ → X}

/-- A splitting into eigenspaces, with independent sign invariance of
the potential. Arbitrary sums of eigenvectors in a repeated eigenspace
are allowed, and the selection need not be linear. -/
structure Blocks (A : X →L[ℝ] X) (V : X → ℝ) (w : κ → ℝ) (Z : X → κ → X) : Prop where
  resolve : ∀ x, ∑ i, Z x i = x
  eigen : ∀ x i, A (Z x i) = w i • Z x i
  reflect : ∀ x i a, V (mix (Z x) (fun j => sign i j * a j)) = V (mix (Z x) a)

omit [DecidableEq κ] [FiniteDimensional ℝ X] in
theorem scale_mix (z : κ → X) (a : κ → ℝ) (t : ℝ) :
    t • mix z a = mix z (fun j => t * a j) := by
  simp only [mix,Finset.smul_sum,smul_smul]

omit [FiniteDimensional ℝ X] in
theorem Blocks.radial (b : Blocks A V w Z) (af : AnalyticOnNhd ℝ F univ)
    (hw : Work F V) (ha : fderiv ℝ F 0 = A)
    (l : Leading (fun t => F t - A t) (m+1) B) (x : X)
    (hp : ∀ a, eval a p = ⟪mix (Z x) a,B (mix (Z x) a)⟫_ℝ) :
    Invariant p := by
  intro i a
  rw [hp,hp]
  apply leading_reflection af hw ha l
  intro t
  rw [scale_mix,scale_mix]
  simp_rw [mul_left_comm t (sign i _)]
  exact b.reflect x i _

theorem Blocks.step (b : Blocks A V w Z) (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hw : Work F V) (f₀ : F 0 = 0) (ha : fderiv ℝ F 0 = A)
    (hh : 0 < h) (rest : ∀ x, (hc.flow (x,0) h).2 = 0)
    (ho : (fun x => F x - A x) =O[𝓝 0] fun x => ‖x‖ ^ (m+1)) :
    (fun x => F x - A x) =O[𝓝 0] fun x => ‖x‖ ^ (m+1+1) := by
  have ag : AnalyticOnNhd ℝ (fun x => F x - A x) univ :=
    fun x hx => (af x hx).sub (A.analyticAt _)
  obtain ⟨B,l,poly⟩ := coefficient (κ := κ) ag ho
  obtain ⟨D,hd,h₀,he⟩ := scaled l (by simp [f₀])
  have hB : B = 0 := by
    apply force_zero l (residual_symmetric af hw ha)
    intro x
    obtain ⟨p,hp⟩ := poly (Z x)
    have hz := vanish hc af f₀ ha (derivative_symmetric hw af.contDiff ha)
      hd he hh rest (b.eigen x) (p := p) (by rw [h₀]; exact hp)
      (b.radial af hw ha l x hp)
    simpa [hz,mix,b.resolve] using (hp (fun _ => 1)).symm
  simpa only [hB,Pi.zero_apply,sub_zero] using l.err

/-- In particular a common half-period reversal suffices. Only the
terminal velocity of every resting launch is needed. -/
theorem Blocks.rigid (b : Blocks A V w Z) (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (hw : Work F V) (f₀ : F 0 = 0) (ha : fderiv ℝ F 0 = A)
    (hh : 0 < h) (rest : ∀ x, (hc.flow (x,0) h).2 = 0) : F = ⇑A := by
  have ag : AnalyticOnNhd ℝ (fun x => F x - A x) univ :=
    fun x hx => (af x hx).sub (A.analyticAt _)
  have hz : (fun x => F x - A x) = 0 := by
    apply flat_zero ag
    intro m
    induction m with
    | zero =>
      simpa [f₀] using (ag 0 (mem_univ _)).differentiableAt.isBigO_sub.norm_right
    | succ m ih => exact b.step hc af hw f₀ ha hh rest ih
  exact funext fun x => sub_eq_zero.mp (congrFun hz x)

assert_kernel_only Blocks.radial
assert_kernel_only Blocks.step
assert_kernel_only Blocks.rigid
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
