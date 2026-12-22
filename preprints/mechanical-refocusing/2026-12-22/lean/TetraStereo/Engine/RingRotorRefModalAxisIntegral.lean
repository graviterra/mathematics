import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAxis

/-! # Mixed resting inputs determine the first signed layer at fourth-degree rank -/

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

variable {κ : Type} {d : κ → ι → ℝ} {S C : κ → ℝ → ℝ} {w : κ → ℝ} {v : κ → X}
    {y : ι → Y} {F G : X → X} {hc : Complete F} {hg : Complete G}
open Radial

theorem mixed_zero {U : X → ℝ} {A T : X →L[ℝ] X}
    (a : Split F U A T) (hg : Complete G)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (f0 : F 0 = 0) (g0 : G 0 = 0) (hn : h ≠ 0)
    {D : ℝ → X → X} (hd : ContDiff ℝ 1 (Function.uncurry D))
    (he : ∀ s x, F (s • x) - G (s • x) = s^(n+1) • D s x)
    (hj : Strip n (posMap a.complete |h|) (posMap hg |h|))
    (x z : X) {l : ℝ} (ef : fderiv ℝ F 0 z = l • z) (eg : fderiv ℝ G 0 z = l • z)
    {R B : ℝ → ℝ} (b : Motion (fun t => l*t) R B) (r0 : R 0 = 0) (b0 : B 0 = 1) :
    (∫ t in (0:ℝ)..|h|, R (|h|-t)^2 * ⟪z,fderiv ℝ (D 0) (ray hg x 0 t) z⟫_ℝ) = 0 := by
  let v := (R (|h|-0) • z,(-B (|h|-0)) • z)
  have e := integral_zero a hg af ag g0 (mem_univ _) hn (perpendicular_univ z A T)
    hd (m := n) (by intro s x; rw [he,sub_self]; simp) hj x v
  refine Eq.trans (intervalIntegral.integral_congr ?_) e
  intro t _
  have j : (fderiv ℝ (hg.atTime t) (0,0) v).1 = R (|h|-t) • z :=
    eigen_tangent hg ag g0 eg (b.reverse |h|) t
  simp only [integrand,zero_smul,zero_add,still hg ag.contDiff g0,j,map_smul,
    eigen_output a.complete af a.work f0 ef b r0 b0,real_inner_smul_right]
  ring

theorem Axes.test (ax : Axes J (near I e H) v w d y)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0) (j : ℕ)
    (lo : ∀ k < j, ∀ i, mom I e i k = mom K f i k)
    (hj : Strip (2*(j+1)) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|)) :
    ∀ i, mom I e i j = mom K f i j := by
  have a := splitField I e H hh
  have b := splitField K f P hp
  have af := mixed_analytic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  have ag := mixed_analytic (Finset.univ.sigma K) (fun p => f p.1 p.2) P
  have c := mixed_cubic (Finset.univ.sigma I) (fun p => e p.1 p.2) H
  have g := mixed_cubic (Finset.univ.sigma K) (fun p => f p.1 p.2) P
  obtain ⟨S,C,wave⟩ := Waves.exists w
  have df : fderiv ℝ (field I e H) 0 = near I e H := c.derivative a.regular
  have dg : fderiv ℝ (field K f P) 0 = near I e H := (g.derivative b.regular).trans cn.symm
  let amp := fun i => coeff j * (mom I e i j - mom K f i j) * (2*(j:ℝ)+3)
  suffices z : ∀ i, amp i = 0 by
    intro i
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp (z i)).resolve_right
      (by positivity))).resolve_left (coeff_ne j))
  apply ax.rank.powers wave (abs_pos.mpr hn) (Traced J y b.complete)
    (fun k => ⟨v k,ax.modal_trace wave _ ag g.still dg k⟩)
    (fun _ hu => ax.traced_cont ag hu)
    (fun _ hu => ax.traced_step wave ag g.still dg hu)
    j amp (fun _ => 1) continuous_const rfl
  intro k u hu
  obtain ⟨x,hx⟩ := hu
  have ef : fderiv ℝ (field I e H) 0 (v k) = w k • v k := by rw [df,ax.mode]
  have eg : fderiv ℝ (field K f P) 0 (v k) = w k • v k := by rw [dg,ax.mode]
  have eq := mixed_zero a b.complete af ag c.still g.still hn
    (delta_smooth I e H K f P (j+1)) (remainder he hf cn j lo) hj
    x (v k) ef eg (wave.flow k) (wave.start k) (wave.velocity k)
  refine Eq.trans (intervalIntegral.integral_congr ?_) eq
  intro t _
  simp only [delta_entry he hf,one_pow,mul_one]
  apply congrArg (_ * ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [entry_axis _ _ (hx i t) (ax.edge k i) (ax.unit i)]
  unfold amp
  ring

theorem Axes.moments (ax : Axes J (near I e H) v w d y)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (cn : near I e H = near K f P) (hn : h ≠ 0)
    (hj : Strip (2*n) (posMap (splitField I e H hh).complete |h|)
      (posMap (splitField K f P hp).complete |h|)) :
    ∀ j < n, ∀ i, mom I e i j = mom K f i j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro lt
    exact ax.test he hf hh hp cn hn j (fun k hk => ih k hk (by omega)) (hj.lower (by omega))

assert_kernel_only mixed_zero
assert_kernel_only Axes.test
assert_kernel_only Axes.moments
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
