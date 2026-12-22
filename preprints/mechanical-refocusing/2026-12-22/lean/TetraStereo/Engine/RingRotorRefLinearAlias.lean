import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefResidual

/-!
# Nonlinear forces are unchanged even if both the force and the schedule are unknown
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

variable {P B₀ : X →L[ℝ] X} {j c : ℝ}


theorem residual_global (r : Split F U A T) (s : Split G V P B₀)
    (ht : h ∈ closure L) (hn : h ≠ 0) (hj : j ∈ closure M) (hm : j ≠ 0)
    (ho : observation F L = observation G M) : F - (A : X → X) = G - (P : X → X) :=
  funext (same_nonlinearity r s ht hn hj hm (r.hidden s.work ho) (s.hidden r.work ho.symm))

theorem residual_germ (r : Split F U A T) (s : Split G V P B₀)
    (ha : AnalyticOnNhd ℝ F univ) (hg : AnalyticOnNhd ℝ G univ)
    (hf : F x = 0) (hp : G x = 0)
    (ht : h ∈ closure L) (hn : 0 < h) (hj : j ∈ closure M) (hm : 0 < j)
    (ho : SameGerm F G L M x) : F - (A : X → X) = G - (P : X → X) :=
  funext (same_nonlinearity r s (mem_singleton h) hn.ne' (mem_singleton j) hm.ne'
    (r.global_hidden ha s.work hg hf ht hn ho)
    (s.global_hidden hg r.work ha hp hj hm (ho.mono fun _ hv => hv.symm)))

/-- Even a change in the continuous-time force can only be linear. -/
theorem difference_linear (r : Split F U A T) (s : Split G V P B₀)
    (ht : h ∈ closure L) (hn : h ≠ 0) (hj : j ∈ closure M) (hm : j ≠ 0)
    (ho : observation F L = observation G M) :
    ∀ x, F x - G x = (A-P) x := by
  intro y
  have hy := congrFun (residual_global r s ht hn hj hm ho) y
  simp only [Pi.sub_apply] at hy
  exact sub_eq_sub_iff_sub_eq_sub.mp hy

assert_kernel_only residual_global
assert_kernel_only residual_germ
assert_kernel_only difference_linear

end TetraStereo.Engine.RingSaddle.Passage
end
