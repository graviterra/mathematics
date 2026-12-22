import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorAsymptoteDark

/-!
# No positive observation time is lost to refocusing
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

open Metric
open scoped NNReal
variable {D J : Set X} {B C E : ℝ} 
variable {A T : X →L[ℝ] X} {h s b K σ : ℝ} {p d : X}


variable {w u : ℝ → X}


variable [FiniteDimensional ℝ X]

/-- For every direction and baseline there is a strictly positive gap
between opposite high-speed arrivals, even at linear resonances. -/
theorem Detects.separates (g : Detects F A A σ K) (o : Offset F A b)
    (hc : Complete F) (hf : Continuous F) (hh : 0 < h)
    (x p : X) (hd : d ≠ 0) :
    ∃ ε > (0:ℝ), ∀ᶠ s in atTop, ε < ‖arrive hc h x p d (-s) - arrive hc h x p d s‖ := by
  obtain ⟨w,u,hw,hu,mw⟩ := linear_response A d
  rw [← hu] at hd ⊢
  exact g.gap o hc hf hh mw hw (fun he => no_free_return hh mw hw he hd) x p

theorem Detects.identifies (g : Detects F A A σ K) (o : Offset F A b)
    (hf : ContDiff ℝ 1 F) (hu : Work F U) (hv : Work G V)
    (hl : h ∈ closure L) (hh : 0 < h)
    (hr : Reversible (limit (travel F L)) V) : F = G := by
  let hc := o.complete hf
  have k := (reversal_iff hc hf hu hv).mp hr h hl
  funext x
  apply sub_eq_zero.mp
  by_contra hn
  obtain ⟨ε,he,hg⟩ := g.separates o hc hf.continuous hh x 0 (d := (F-G) x) hn
  obtain ⟨s,hs⟩ := hg.exists
  have hd (t : ℝ) : arrive hc h x 0 ((F-G) x) t = (hc.atTime h (x,0)).1 := by
    have e := congrArg Prod.fst (k (x,0) t)
    exact e
  rw [hd,hd,sub_self,norm_zero] at hs
  exact hs.not_ge he.le

theorem Detects.recovers (g : Detects F A A σ K) (o : Offset F A b)
    (hf : ContDiff ℝ 1 F) (hu : Work F U) (hv : Work G V)
    (hl : h ∈ closure L) (hh : 0 < h)
    (he : observation F L = observation G M) : F = G := by
  have eq : limit (travel F L) = limit (travel G M) := by
    unfold observation at he
    unfold limit
    rw [he]
  exact g.identifies o hf hu hv hl hh (eq.symm ▸ hv.limit M)

assert_kernel_only Detects.separates
assert_kernel_only Detects.identifies
assert_kernel_only Detects.recovers

end TetraStereo.Engine.RingSaddle.Passage
end
