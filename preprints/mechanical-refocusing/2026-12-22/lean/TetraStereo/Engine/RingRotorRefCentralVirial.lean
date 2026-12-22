import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCentralCore
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A lower virial bound makes every endpoint fibre bounded

The comparison with free motion costs a quadratic correction in time.
The correction depends on the starting position and potential, independently
of launch speed. The force may diverge arbitrarily fast at the deleted set.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Punctured

open Set Filter
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {Ω : Set X} {U V : X → ℝ} {F G D : X → X} {q v : ℝ → X} {x p y : X} {B h : ℝ} {L M : Set ℝ}

def Floor (Ω : Set X) (F : X → X) (U : X → ℝ) (B : ℝ) :=
  ∀ x ∈ Ω, -B ≤ ⟪x,F x⟫_ℝ - 2 * U x

theorem Clear.radius (m : Clear Ω F q v) (hu : WorkOn Ω F U) (hb : Floor Ω F U B) (hh : 0 ≤ h) :
    ‖q 0 + h • v 0‖^2 + h^2 * (2 * U (q 0) - B) ≤ ‖q h‖^2 := by
  let C := 2 * (kinetic (v 0) + U (q 0)) - B
  let g := fun t => ⟪q t,v t⟫_ℝ - t * C
  have dg (t : ℝ) : HasDerivAt g (⟪q t,F (q t)⟫_ℝ + ‖v t‖^2 - C) t := by
    simpa only [real_inner_self_eq_norm_sq,one_mul] using
      ((m.1.position t).inner ℝ (m.1.velocity t)).sub ((hasDerivAt_id' t).mul_const C)
  have mg : Monotone g := by
    apply monotone_of_hasDerivAt_nonneg dg
    intro t
    change 0 ≤ ⟪q t,F (q t)⟫_ℝ + ‖v t‖^2 - C
    unfold C
    rw [← m.energy hu 0 t]
    unfold kinetic
    linarith only [hb (q t) (m.2 t)]
  let f := fun t => ‖q t‖^2 - (2 * t * g 0 + t^2*C)
  have df (t : ℝ) : HasDerivAt f (2 * (g t - g 0)) t := by
    convert (m.1.position t).norm_sq.sub
      ((((hasDerivAt_id' t).const_mul 2).mul_const (g 0)).add
        (((hasDerivAt_id' t).pow 2).mul_const C)) using 1
    unfold g
    ring
  have mf : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (HasDerivAt.continuousOn fun t _ => df t) (fun t _ => (df t).hasDerivWithinAt)
      (fun _ ht => mul_nonneg (by norm_num) (sub_nonneg.mpr (mg (interior_subset ht))))
  have e := mf self_mem_Ici hh hh
  simp only [f,g,C,kinetic,zero_mul,sub_zero] at e
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [e]

/-- An explicit speed bound on every successful launch with these endpoints. -/
theorem Hits.speed (m : Hits Ω F (x,p) h y) (hu : WorkOn Ω F U) (hb : Floor Ω F U B) (hh : 0 < h) :
    ‖p‖ ≤ (Real.sqrt (‖y‖^2 - h^2 * (2 * U x - B)) + ‖x‖) / h := by
  obtain ⟨q,v,run,hq,hv,rfl⟩ := m
  have r := run.radius hu hb hh.le
  rw [hq,hv] at r
  have bound := Real.le_sqrt_of_sq_le (le_sub_iff_add_le.mpr r)
  have w := norm_le_norm_sub_add (h • p) (-x)
  rw [sub_neg_eq_add,add_comm (h • p),norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at w
  rw [le_div_iff₀ hh,mul_comm]
  exact w.trans (add_le_add bound le_rfl)

variable [FiniteDimensional ℝ X]

/-- A position-only first integral at one positive time has zero gradient
everywhere on the puncture. No regularity at the excluded point is assumed. -/
theorem WorkOn.flat (hu : WorkOn Ω F U) (hb : Floor Ω F U B) (hh : 0 < h)
    (hw : WorkOn Ω D V) (hi : fixed Ω F V h)
    (hp : ∀ p, Patch Ω F (x,p)) : D x = 0 := by
  obtain ⟨y,hy⟩ := hi.collapse hw (p := 0) (fun _ => hp _)
  let K := (Real.sqrt (‖y‖^2 - h^2 * (2 * U x - B)) + ‖x‖) / h
  by_contra hd
  have hp := norm_pos_iff.mpr hd
  let s := (K+1) / ‖D x‖
  have hs : ‖0 + s • D x‖ ≤ K := (hy s).speed hu hb hh
  rw [zero_add,norm_smul,Real.norm_eq_abs] at hs
  have e := (mul_le_mul_of_nonneg_right (le_abs_self s) hp.le).trans hs
  rw [show s * ‖D x‖ = K+1 from div_mul_cancel₀ _ hp.ne'] at e
  exact (lt_add_one K).not_ge e

theorem Core.recovers (hu : Core F U) (hb : Floor puncture F U B)
    (hv : WorkOn puncture G V)
    (hh : 0 < h) (hl : h ∈ closure L) (he : reports puncture F L = reports puncture G M) :
    ∀ x ≠ 0, F x = G x := by
  intro x hx
  have hd := hu.work.flat hb hh (hu.work.minus hv) (hu.work.learn hv hl he) (hu.patch hx)
  exact sub_eq_zero.mp hd

assert_kernel_only Clear.radius
assert_kernel_only Hits.speed
assert_kernel_only WorkOn.flat
assert_kernel_only Core.recovers

end TetraStereo.Engine.RingSaddle.Passage.Punctured
end
