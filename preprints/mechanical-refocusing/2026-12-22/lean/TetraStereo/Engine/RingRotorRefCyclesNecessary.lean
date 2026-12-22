import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCyclesReversing
import TetraStereo.Engine.RingRotorRefRouteSpring

/-! # Necessity of a sign-changing harmonic frequency on the common schedule -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory Function
open scoped Topology InnerProductSpace

variable {f V q v : ℝ → ℝ} {h r a b x t T : ℝ}

open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U Z : X → ℝ} {d : X} {L M : Set ℝ} {k : ℝ} {A B : X →L[ℝ] X}

open SpringRange
variable {j τ : ℝ}
omit [FiniteDimensional ℝ X] in
theorem span_read {x : X} (hd : ⟪d,d⟫_ℝ = 1) (hx : x ∈ Submodule.span ℝ {d}) :
    x = ⟪d,x⟫_ℝ • d := by
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [real_inner_smul_right,hd,mul_one]

theorem necessary_line (r : Split F U A B) (h₀ : F 0 = 0)
    (u : Resonance A B L d k) (hf : changesSign L k)
    (line : resonantSpace A B L ≤ Submodule.span ℝ {d})
    (hv : Work G Z) (he : observation F L = observation G L) :
    ∃ a ∈ spectrum L true, ∀ x, F x - G x = ((a-k^2)*⟪d,x⟫_ℝ) • d := by
  obtain ⟨⟨s,hs,sn⟩,all⟩ := reversing_line r h₀ u hf line hv he
  obtain ⟨n,hn,_,e⟩ := all s hs sn
  let j := (n:ℝ)*π/|s|
  have jp : 0 < j := by unfold j; have := abs_pos.mpr sn; positivity
  have times (t : ℝ) (ht : t ∈ L) : sin (j*t) = 0 := by
    by_cases tz : t = 0
    · simp [tz]
    obtain ⟨m,hm,_,ej⟩ := all t ht tz
    have sq : j^2 = (m*π/|t|)^2 := by
      have eq : -(j^2)*⟪d,d⟫_ℝ = -((m*π/|t|)^2)*⟪d,d⟫_ℝ := (e d).symm.trans (ej d)
      simpa only [u.unit,mul_one,neg_inj] using eq
    have p : 0 < (m:ℝ)*π/|t| := by have := abs_pos.mpr tz; positivity
    have l : j = (m:ℝ)*π/|t| := by nlinarith
    have z : sin (j*|t|) = 0 := by rw [l,div_mul_cancel₀ _ (abs_ne_zero.mpr tz),sin_nat_mul_pi]
    rcases le_total 0 t with zt|zt
    · rwa [abs_of_nonneg zt] at z
    simpa only [abs_of_nonpos zt,mul_neg,sin_neg,neg_eq_zero] using z
  have change' : changesSign L j := by
    by_contra no
    have always (t : ℝ) (ht : t ∈ L) : Reads G d t 1 := by
      have c := (sin_eq_zero_iff_cos_eq.mp (times t ht)).resolve_right (fun e => no ⟨t,ht,e⟩)
      intro q v m
      have mm : Motion (Census.Spring.force j) (fun t => ⟪d,q t⟫_ℝ) (fun t => ⟪d,v t⟫_ℝ) :=
        project_motion m e
      have eq := (mm.unique (Census.Spring.smooth j)
        (Census.Spring.motion jp.ne' ⟪d,q 0⟫_ℝ ⟪d,v 0⟫_ℝ)
        (by simp [Census.Spring.position]) (by simp [Census.Spring.velocity]) t).1
      simpa only [Census.Spring.position,times t ht,c,mul_one,one_mul,mul_zero,add_zero] using eq
    obtain ⟨v,hv,flip⟩ := hf
    have a := ((r.axis _ _ u).reads (u.times v hv)).unique r.complete u.unit
      (Reads.transfer he.symm always hv)
    linarith
  refine ⟨j^2,⟨j,jp,rfl,times,iff_of_true change' rfl⟩,fun x => ?_⟩
  refine (span_read u.unit (line (r.hidden_resonant hs sn hv he x))).trans ?_
  rw [inner_sub_right,(r.axis _ _ u).project,e]
  unfold j
  ring_nf

assert_kernel_only span_read
assert_kernel_only necessary_line

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
