import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefJetPeel
import TetraStereo.Engine.RingRotorRefJetProbe
import TetraStereo.Engine.RingRotorRefBlow

/-!
# At every order through five the first unaccounted force difference must be invisible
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

theorem velocity_observe (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (t : ℝ) (z : X × X) :
    velocityDerivative (fun z => (hc.atTime t z).1) z = verticalBlock hc t z := by
  have hp := ((Census.linearization hc hf z).2 t).hasFDerivAt.fst
  rw [velocityDerivative,hp.fderiv]
  rfl

theorem Cubic.test_jet (c : Cubic F P A T N)
    (r : Split F U A T) (af : AnalyticOnNhd ℝ F univ)
    (hg : Complete G) (ag : AnalyticOnNhd ℝ G univ) (hg₀ : G 0 = 0)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, SameJet (r.complete.atTime |t|) (hg.atTime |t|))
    {D : ℝ → X} {m : ℕ} (hm : m ≤ 5) (hd : Continuous D)
    (he : ∀ s : ℝ, F (s • x)-G (s • x)-(s^m) • D s ∈ quiet A T L) :
    D 0 ∈ quiet A T L := by
  obtain ⟨w,u,hw,hu,mw⟩ := linear_response P (D 0)
  obtain ⟨q,v,hq,hv,mq⟩ := linear_response A (D 0)
  refine ⟨q,v,hq,hv,mq,fun t ht => ?_⟩
  have aq : AnalyticOnNhd ℝ (fun z => (r.complete.atTime |t| z).1) univ :=
    fun z hz => analyticAt_fst.comp (r.complete.analytic_atTime af |t| z hz)
  obtain ⟨hb,ho⟩ := velocity_test_odd (x := x) aq
    (hd.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto)
    (fun p => by
      simp only [velocity_observe r.complete r.regular]
      exact r.peel af hg ag hg₀ hl hn ht (hj t ht) hm he p)
  rw [velocity_observe r.complete r.regular] at hb
  rw [← hu] at hb ho
  have ht' := c.block_silent r.complete af r.work (abs_nonneg t) mw hw hb ho
  exact c.undetected mw hw mq hq (hv.trans hu.symm) (abs_nonneg t) ht'.1 ht'.2

assert_kernel_only velocity_observe
assert_kernel_only Cubic.test_jet

end TetraStereo.Engine.RingSaddle.Passage
end
