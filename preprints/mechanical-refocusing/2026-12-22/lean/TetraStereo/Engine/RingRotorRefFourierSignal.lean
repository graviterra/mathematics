import TetraStereo.Engine.RingRotorRefFourierModes

/-!
# Extraction of the mixed and resting entries from the response ODE
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Fourier

open Real Set Filter Asymptotics
open scoped Topology InnerProductSpace ContDiff

open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {F G : X → X} {P : X →L[ℝ] X} {C : X × X → X × X} {N : ℝ → X → X}
  {h : ℝ}

open LinearFlow

variable {a d : X} {b : X →L[ℝ] ℝ}
  {B D : X × X → X × X} {α : ℝ} {j r : ℕ}

def entry (j : ℕ) (α : ℝ) := -(21*α*π/100)*R j/4

def rest (j : ℕ) (α : ℝ) := α*π^2/2*bracket j

theorem entry_ne (r : ℕ) (h : α ≠ 0) : entry (2*r) α ≠ 0 := by
  have p := nonzero r
  unfold entry
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) h) pi_ne_zero) (by norm_num))) p) (by norm_num)

theorem rest_ne (j : ℕ) (h : α ≠ 0) : rest j α ≠ 0 := by
  exact mul_ne_zero (div_ne_zero (mul_ne_zero h (pow_ne_zero _ pi_ne_zero)) (by norm_num))
    (bracket_pos j).ne'

theorem fifth :
    entry 2 9 = -669*π/34000 ∧ rest 2 9 = 555039*π^2/1700000 := by
  unfold entry rest bracket
  rw [R_five]
  constructor <;> ring

theorem amplitudes {u v : ℝ → ℝ}
    (a : ∀ t, HasDerivAt u ((v t - 6*α*π/25*wave (2*j+1) t) / 4) t)
    (b : ∀ t, HasDerivAt v ((-25*u t + 3*α*π/4*slope (2*j+1) t) / 4) t)
    (p : u (2*π) = u 0) (q : v (2*π) = v 0) :
    u 0 = 0 ∧ v 0 = 4*(21*α*π/100)*R j + 6*α*π/25 ∧
      deriv u 0 = (21*α*π/100)*R j := by
  have c := initial j (21*α*π/100) u (fun t => v t - 6*α*π/25*wave (2*j+1) t) a
    (fun t => by
      convert (b t).sub ((wave_deriv (2*j+1) t).const_mul (6*α*π/25)) using 1
      ring) p (by simp [wave,q])
  simp only [wave,cos_zero,one_pow,mul_one] at c
  have e := (a 0).deriv
  simp only [wave,cos_zero,one_pow,mul_one] at e
  exact ⟨c.1,by linarith [c.2],by linarith [c.2]⟩

def tangent (a : X) (t : ℝ) : X × X := ((-sin t) • a,(-4*cos t) • a)

theorem orbit_deriv (a : X) (t : ℝ) : HasDerivAt (orbit a) (tangent a t) t :=
  ((hasDerivAt_cos t).smul_const a).prodMk (((hasDerivAt_sin t).const_mul (-4:ℝ)).smul_const a)

theorem orbit_ends (a : X) : orbit a (2*π) = orbit a 0 := by simp [orbit]

theorem orbit_start (a : X) : orbit a 0 = (a,0) := by simp [orbit]

theorem tangent_start (a : X) : tangent a 0 = (-4:ℝ) • ((0:X),a) := by
  simp [tangent,Prod.smul_mk]

def lift (P : X →L[ℝ] X) : X × X →L[ℝ] X × X :=
  (ContinuousLinearMap.snd ℝ X X).prod (P.comp (ContinuousLinearMap.fst ℝ X X))

theorem tangent_lift (ha : P a = (-16:ℝ) • a) (t : ℝ) :
    lift P (orbit a t) = (4:ℝ) • tangent a t := by
  change ((-4*sin t) • a,P (cos t • a)) = _
  simp only [map_smul,ha,tangent,Prod.smul_mk,smul_smul]
  congr 2 <;> ring

structure Correction (C : X × X → X × X) (a : X) (b : X →L[ℝ] ℝ) : Prop where
  launch : ∀ t, C (orbit a t) = (3*π/4:ℝ) • tangent a t
  mixed : ∀ t d, b (fderiv ℝ C (orbit a t) (0,d)).1 = 6*π/25*b d ∧
    b (fderiv ℝ C (orbit a t) (0,d)).2 = 0

theorem fst_lin (z : X × X) : ContinuousLinearMap.fst ℝ X X z = z.1 := rfl
theorem snd_lin (z : X × X) : ContinuousLinearMap.snd ℝ X X z = z.2 := rfl
theorem fst_action (s : ℝ) (z : X × X) : (s • z).1 = s • z.1 := rfl
theorem snd_action (s : ℝ) (z : X × X) : (s • z).2 = s • z.2 := rfl

theorem mixed_velocity (ha : P a = (-16:ℝ) • a) (hb : ∀ x, b (P x) = -25*b x)
    (hc : Correction C a b) (hD : Differentiable ℝ D) (hB : Differentiable ℝ B)
    (e : ∀ t, B (orbit a t) = (0,wave (2*j+1) t • d))
    (he : ∀ t, let z := orbit a t
      fderiv ℝ D z (lift P z) = lift P (D z) + fderiv ℝ B z (C z) - fderiv ℝ C z (B z)) :
    b (fderiv ℝ D (a,0) (0,a)).1 = entry j (b d) ∧
    b (D (a,0)).2 = 4*(21*b d*π/100)*R j + 6*b d*π/25 := by
  let u := fun t => b (D (orbit a t)).1
  let v := fun t => b (D (orbit a t)).2
  have du (t : ℝ) : HasDerivAt u (b (fderiv ℝ D (orbit a t) (tangent a t)).1) t :=
    (qObs b).hasFDerivAt.comp_hasDerivAt t
      ((hD _).hasFDerivAt.comp_hasDerivAt t (orbit_deriv a t))
  have dv (t : ℝ) : HasDerivAt v (b (fderiv ℝ D (orbit a t) (tangent a t)).2) t :=
    (vObs b).hasFDerivAt.comp_hasDerivAt t
      ((hD _).hasFDerivAt.comp_hasDerivAt t (orbit_deriv a t))
  have key (t : ℝ) :
      b (fderiv ℝ D (orbit a t) (tangent a t)).1 =
        (v t - 6*b d*π/25*wave (2*j+1) t) / 4 ∧
      b (fderiv ℝ D (orbit a t) (tangent a t)).2 =
        (-25*u t + 3*b d*π/4*slope (2*j+1) t) / 4 := by
    have r := (hB _).hasFDerivAt.comp_hasDerivAt t (orbit_deriv a t)
    simp only [Function.comp_def,e] at r
    have dr := r.unique ((hasDerivAt_const t (0:X)).prodMk ((wave_deriv (2*j+1) t).smul_const d))
    have k := he t
    dsimp only at k
    rw [tangent_lift ha,hc.launch,map_smul,map_smul,dr,e] at k
    have eq := congrArg (qObs b) k
    have ev := congrArg (vObs b) k
    have m := hc.mixed t (wave (2*j+1) t • d)
    simp only [map_smul,map_sub,map_add,qObs,vObs,ContinuousLinearMap.comp_apply,
      fst_lin,snd_lin,smul_eq_mul,
      lift,ContinuousLinearMap.prod_apply,map_zero,hb,m.1,m.2] at eq ev
    unfold u v
    exact ⟨by linarith only [eq],by linarith only [ev]⟩
  have p := amplitudes (u := u) (v := v) (α := b d) (j := j)
    (fun t => by rw [← (key t).1]; exact du t)
    (fun t => by rw [← (key t).2]; exact dv t)
    (by simp only [u,orbit_ends]) (by simp only [v,orbit_ends])
  rw [(du 0).deriv,tangent_start,map_smul] at p
  simp only [u,v,orbit_start,map_smul,smul_eq_mul,fst_action] at p
  refine ⟨?_,p.2.1⟩
  unfold entry
  linarith only [p.2.2]

assert_kernel_only mixed_velocity
assert_kernel_only entry_ne
assert_kernel_only rest_ne
assert_kernel_only fifth
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
