import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefDual

/-!
# A linear constraint on an endpoint cloud forces undetectable refocusing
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


theorem blind_quiet (g : Detects F A T σ K) (o : Offset F A b)
    (hc : Complete F) (hf : Continuous F) (hh : 0 ≤ h)
    (mw : Motion A w u) (hw : w 0 = 0)
    (hp : ∀ a : X, ⟪u 0,(hc.atTime h (x,a)).1⟫_ℝ = C) :
    w h = 0 ∧ ∀ t ∈ Icc 0 h, T (w t) = 0 := by
  have he := blind_refocus o hc hh mw hw hp
  refine ⟨he,fun t ht => ?_⟩
  rcases hh.eq_or_lt with rfl|hh'
  · simp [le_antisymm ht.2 ht.1,hw]
  by_contra hn
  have hd : ∃ t ∈ Icc 0 h, T ((fun s => w (h-s)) t) ≠ 0 :=
    ⟨h-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,by simpa using hn⟩
  have hr := g.resonant_gap o hc hf hh' (mw.reverse h) (by simpa using he)
    (by simpa using hw) hd x 0
  obtain ⟨s,hs⟩ := hr.exists
  have hs' := (signal_pos hh' (mw.reverse h) hd).trans hs
  simp only [sub_self,inner_neg_left,inner_sub_right,arrive,hp,mul_zero] at hs'
  exact lt_irrefl _ hs'

omit [FiniteDimensional ℝ X] in
theorem blind_absolute (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hp : ∀ a : X, ⟪d,(hc.atTime h (x,a)).1⟫_ℝ = C) :
    ∀ a : X, ⟪d,(hc.atTime |h| (x,a)).1⟫_ℝ = C := by
  rcases le_total 0 h with h₁|h₂
  · rwa [abs_of_nonneg h₁]
  rw [abs_of_nonpos h₂]
  intro a
  have he := (((hc.run (x,a)).reverse 0).unique hf (hc.run (x,-a))
    (by simp [hc.start]) (by simp [hc.start]) h).1
  simp only [zero_sub] at he
  exact (congrArg (fun y => ⟪d,y⟫_ℝ) he).trans (hp (-a))

/-- A single nonempty open velocity window suffices at each duration.
The center and the observed constant may both depend on time. -/
theorem cloud_quiet (g : Detects F A T σ K) (o : Offset F A b)
    (hc : Complete F) (ha : AnalyticOnNhd ℝ F univ)
    (hp : ∀ t ∈ L, ∃ p : X, ∃ c : ℝ, ∀ᶠ a in 𝓝 p, ⟪d,(hc.atTime t (x,a)).1⟫_ℝ = c) :
    d ∈ quiet A T L := by
  obtain ⟨w,u,hw,hu,mw⟩ := linear_response A d
  refine ⟨w,u,hw,hu,mw,fun t ht => ?_⟩
  obtain ⟨p,c,hp⟩ := hp t ht
  have han : AnalyticOnNhd ℝ (fun a => ⟪d,(hc.atTime t (x,a)).1⟫_ℝ) univ :=
    fun a _ => ((innerSL ℝ d).analyticAt _).comp (analyticAt_fst.comp
      ((hc.analytic_atTime ha t (x,a) (mem_univ _)).comp (analyticAt_const.prod analyticAt_id)))
  have he := han.eq_of_eventuallyEq (g := fun _ => c) (fun _ _ => analyticAt_const) hp
  apply blind_quiet g o hc (show ContDiff ℝ 1 F from ha.contDiff).continuous (abs_nonneg t) mw hw (x := x) (C := c)
  rw [hu]
  exact blind_absolute hc ha.contDiff (congrFun he)

assert_kernel_only blind_quiet
assert_kernel_only blind_absolute
assert_kernel_only cloud_quiet

end TetraStereo.Engine.RingSaddle.Passage
end
