import TetraStereo.Engine.RingRotorRefFourierRest

/-!
# A fixed-time coefficient theorem for analytic mechanical systems
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {P : X →L[ℝ] X} {C : X × X → X × X} {N : ℝ → X → X}
  {h : ℝ}

open LinearFlow

variable {a d : X} {b : X →L[ℝ] ℝ}
  {B D : X × X → X × X} {α : ℝ} {j r : ℕ}

/-- Signals are stated as two-sided limits of the actual time maps.
The first differentiates once in the launch velocity before scaling. -/
def Reading (A T : X × X → X × X) (a : X) (b : X →L[ℝ] ℝ) (j : ℕ) (α : ℝ) : Prop :=
  Scaled (2*j+2) (fun s => b (fderiv ℝ (fun z => A z - T z) (s • a,0) (0,a)).1)
    (entry j α) ∧
  Scaled (2*j+5) (fun s => b (A (s • a,0) - T (s • a,0)).1) (rest j α)

theorem correction (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (h0 : F 0 = 0) (hl : fderiv ℝ F 0 = P) (hg : Complete P)
    (hn : ContDiff ℝ 1 (Function.uncurry N))
    (he : ∀ (s : ℝ) x, F (s • x) = s • P x + s^3 • N s x)
    (c : Leading (fun z => hc.atTime (2*π) z - hg.atTime (2*π) z) 3 C)
    (ha : P a = (-16:ℝ) • a) (hb : ∀ x, b (P x) = -25*b x)
    (gc : ∀ s : ℝ, N 0 (s • a) = (-4*s^3) • a)
    (dg : ∀ (s : ℝ) v, b (fderiv ℝ (N 0) (s • a) v) = -12*s^2*b v) :
    Correction C a b := by
  have u : LinearFlow P (U hc) :=
    ⟨U_cont hc af,U_start hc,U_motion hc af h0 hl⟩
  have eq := cubic_integral hc af h0 hl hg hn he c
  have ng : ContDiff ℝ 1 (N 0) := hn.comp (contDiff_const.prodMk contDiff_id)
  refine ⟨fun t => ?_,u.transverse ha hb ng dg (c.smooth.differentiable (by simp)) eq⟩
  rw [u.cubic ha gc eq,tangent,Prod.smul_mk,smul_smul,smul_smul]
  congr 2 <;> ring

theorem reading {S : (X × X) →L[ℝ] X × X}
    (hc : Complete F) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (h0 : F 0 = 0) (hl : fderiv ℝ F 0 = P)
    (hs : Complete P) (hs0 : hs.atTime (2*π) = S)
    (hs1 : ∀ t, S (orbit a t) = orbit a t)
    (hs2 : ∀ z : X × X, S (0,F z.1 - G z.1) = (0,F z.1 - G z.1))
    (hs3 : ∀ z, S (flip X (hc.atTime (2*π) z - hg.atTime (2*π) z)) =
      flip X (hc.atTime (2*π) z - hg.atTime (2*π) z))
    (hn : ContDiff ℝ 1 (Function.uncurry N))
    (he : ∀ (s : ℝ) x, F (s • x) = s • P x + s^3 • N s x)
    (ha : P a = (-16:ℝ) • a) (hb : ∀ x, b (P x) = -25*b x)
    (gc : ∀ s : ℝ, N 0 (s • a) = (-4*s^3) • a)
    (dg : ∀ (s : ℝ) v, b (fderiv ℝ (N 0) (s • a) v) = -12*s^2*b v)
    (hf : (fun x => F x - G x) =O[𝓝 0] fun x => ‖x‖^(2*j+1))
    (hd : (fun z => hc.atTime (2*π) z - hg.atTime (2*π) z)
      =O[𝓝 0] fun z => ‖z‖^(2*j+3))
    (hp : (fun z => hc.atTime (2*π) z - S z) =O[𝓝 0] fun z => ‖z‖^3)
    (hj : 1 ≤ j)
    (hm : Scaled (2*j+1) (fun s => F (s • a) - G (s • a)) d) :
    Reading (hc.atTime (2*π)) (hg.atTime (2*π)) a b j (b d) := by
  have ap := hc.analytic_atTime af (2*π)
  have aq := hg.analytic_atTime ag (2*π)
  obtain ⟨C,c⟩ := leading (fun z _ => (ap z (mem_univ _)).sub (S.analyticAt z)) hp
  obtain ⟨D,l⟩ := leading (fun z _ => (ap z (mem_univ _)).sub (aq z (mem_univ _))) hd
  obtain ⟨H,k⟩ := leading (fun z _ => (af z (mem_univ _)).sub (ag z (mem_univ _))) hf
  have c' : Leading (fun z => hg.atTime (2*π) z - S z) 3 C := by
    refine ⟨fun z _ => (aq z (mem_univ _)).sub (S.analyticAt z),c.ana,c.hom,?_⟩
    refine (c.err.sub (hd.trans (jet_norm_pow_mono (by omega)))).congr_left ?_
    intro z; simp only [Pi.sub_apply]; abel
  have hC := correction hc af h0 hl hs hn he (C := C) (by rw [hs0]; exact c) ha hb gc dg
  have df : ContDiff ℝ 1 F := af.contDiff
  have dg' : ContDiff ℝ 1 G := ag.contDiff
  have db := leading_vertical k
  have ke (t : ℝ) : ((0:X),H (orbit a t).1) = (0,wave (2*j+1) t • d) := by
    unfold orbit wave
    rw [k.hom,tendsto_nhds_unique (k.ray a) hm]
  have mm := mixed_velocity ha hb hC (l.smooth.differentiable (by simp))
    (db.smooth.differentiable (by simp)) ke
    (fun t => response_identity ap aq (X := Flight.field F)
      (contDiff_snd.prodMk (df.comp contDiff_fst)) (by simp [Flight.field,h0])
      (lift_deriv af hl)
      (Census.generated hc df (2*π) |>.intertwine (ap.contDiff.differentiable one_ne_zero))
      (Census.generated hg dg' (2*π) |>.intertwine (aq.contDiff.differentiable one_ne_zero))
      l c' db (hs1 t) (fun z => by
        simp only [Flight.field,Prod.mk_sub_mk,sub_self]
        exact hs2 z))
  have ha0 : S (a,0) = (a,0) := by simpa only [orbit_start] using hs1 0
  refine ⟨?_,resting (Census.reversible hc df (2*π)) (Census.reversible hg dg' (2*π))
    l c c' ha0 hs3 hC mm.1 mm.2⟩
  have m : Scaled 0 (fun _ : ℝ => ((0:X),a)) (0,a) := by
    simp [Scaled]
  have u := scale_map (qObs b) (scaled_apply (l.derivative (a,0)) m)
  simpa only [qObs,ContinuousLinearMap.comp_apply,fst_lin,mm.1,Prod.smul_mk,smul_zero,
    Nat.add_zero] using u

assert_kernel_only reading
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
