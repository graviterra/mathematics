import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefThird

/-!
# Every informative scalar response is visible at first or third order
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

open MeasureTheory
variable {s : ℝ}

variable {P : X →L[ℝ] X} {N : ℝ → X → X}


/-- A nonzero leading power of the *position* reading from rest.
The coefficient function is continuous at and away from zero. -/
def ShowsOrder (hc : Complete F) (h : ℝ) (d : X) (n : ℕ) :=
  ∃ (p : X) (g : ℝ → ℝ), Continuous g ∧ g 0 ≠ 0 ∧
    ∀ s : ℝ, ⟪d,(hc.atTime h (0,s • p)).1⟫_ℝ = s^n * g s

theorem Cubic.linear_reading (c : Cubic F P A T N) (hc : Complete F)
    (ha : AnalyticOnNhd ℝ F univ) (hu : Work F U) (mw : Motion P w u)
    (hw : w 0 = 0) (he : w h ≠ 0) : ShowsOrder hc h (u 0) 1 := by
  let g := fun s => ⟪u 0,divided hc (w h) s h⟫_ℝ
  have hp : Continuous (fun s : ℝ => (s,h)) := continuous_id'.prodMk continuous_const
  have hd := (continuous_divided hc ha (w h)).comp hp
  simp only [Function.comp_def, Function.uncurry] at hd
  have hg : Continuous g := (continuous_const (y := u 0)).inner hd
  refine ⟨w h,g,hg,?_,fun s => ?_⟩
  · have hf : ContDiff ℝ 1 F := ha.contDiff
    obtain ⟨q,v,hq,hv,mq⟩ := linear_response P (w h)
    have hy := divided_linear hc ha c.still mq hq (c.derivative hf) h
    rw [hv] at hy
    have hp := impulse_dual (derivative_symmetric hu hf (c.derivative hf)) mq hq mw hw h
    rw [hv] at hp
    unfold g
    rw [hy,hp]
    exact fun hz => he (inner_self_eq_zero.mp hz)
  · unfold g
    rw [divided_exact hc ha c.still,real_inner_smul_right,pow_one]

theorem Cubic.third_reading (c : Cubic F P A T N) (hc : Complete F)
    (ha : AnalyticOnNhd ℝ F univ) (hu : Work F U) (hh : 0 < h) (mw : Motion P w u)
    (hw : w 0 = 0) (he : w h = 0) (hn : ∃ t ∈ Icc 0 h, T (w t) ≠ 0) :
    ShowsOrder hc h (u 0) 3 := by
  obtain ⟨t,ht,he'⟩ := hn
  have hm : ∃ t ∈ Icc 0 h, T ((fun s => w (h-s)) t) ≠ 0 :=
    ⟨h-t,⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩,by simpa using he'⟩
  obtain ⟨g,hg,hp,_,hval⟩ := c.leading hc ha hu hh (mw.reverse h)
    (by simpa using he) (by simpa using hw) hm
  refine ⟨-u h,fun s => -g s,hg.neg,neg_ne_zero.mpr hp.ne',fun s => ?_⟩
  simpa [mul_neg,inner_neg_left] using congrArg Neg.neg (hval s)

omit [FiniteDimensional ℝ X] in
theorem Cubic.undetected (c : Cubic F P A T N)
    (mw : Motion P w u) (hw : w 0 = 0) (mq : Motion A q v)
    (hq : q 0 = 0) (hv : v 0 = u 0) (hh : 0 ≤ h) (he : w h = 0)
    (ht : ∀ t ∈ Icc 0 h, T (w t) = 0) :
    q h = 0 ∧ ∀ t ∈ Icc 0 h, T (q t) = 0 := by
  have m : Flight.Newton A w u h :=
    ⟨fun t _ => mw.position t,fun t h' => by rw [← c.agrees _ (ht t h')]; exact mw.velocity t⟩
  have e := ((mq.segment h).agree m A.contDiff (hq.trans hw.symm) hv).1
  exact ⟨(e (right_mem_Icc.mpr hh)).trans he,fun t h' => by rw [e h'];exact ht t h'⟩

assert_kernel_only Cubic.linear_reading
assert_kernel_only Cubic.third_reading
assert_kernel_only Cubic.undetected

end TetraStereo.Engine.RingSaddle.Passage
end
