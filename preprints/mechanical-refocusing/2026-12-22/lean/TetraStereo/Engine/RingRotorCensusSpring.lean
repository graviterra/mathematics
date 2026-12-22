import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusCurvature

/-!
# Exact ambiguity spectrum of a harmonic oscillator

For the fixed oscillator of frequency k every integer multiple of
π/k is ambiguous. The same competitor of frequency 3k works at
every one of those times. All other times identify the reference.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census.Spring

open Set Real

def force (k x : ℝ) := -(k^2)*x
def potential (k x : ℝ) := k^2*x^2/2
def position (k x u t : ℝ) := x*cos (k*t) + u/k*sin (k*t)
def velocity (k x u t : ℝ) := -x*k*sin (k*t) + u*cos (k*t)

variable {k h : ℝ} {L M : Set ℝ}

theorem work (k : ℝ) : Work (force k) (potential k) := by
  intro x
  rw [hasFDerivAt_iff_hasDerivAt]
  convert (((hasDerivAt_id' x).pow 2).const_mul (k^2)).div_const 2 using 1
  simp [innerSL_apply_apply,force]
  ring

theorem smooth (k : ℝ) : ContDiff ℝ 1 (force k) := by unfold force; fun_prop

theorem curve (k x : ℝ) : curvature (force k) k x := by
  intro u
  have he : HasDerivAt (force k) (-(k^2)) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-(k^2))
  rw [he.hasFDerivAt.fderiv]
  simp [Real.norm_eq_abs,sq_abs]
  exact le_of_eq (by ring)

theorem motion (hk : k ≠ 0) (x u : ℝ) :
    Motion (force k) (position k x u) (velocity k x u) := by
  constructor
  · intro t
    have he : HasDerivAt (fun r => k*r) k t := by
      simpa using (hasDerivAt_id' t).const_mul k
    convert (he.cos.const_mul x).add (he.sin.const_mul (u/k)) using 1
    unfold velocity
    field_simp
  · intro t
    have he : HasDerivAt (fun r => k*r) k t := by
      simpa using (hasDerivAt_id' t).const_mul k
    convert (he.sin.const_mul (-x*k)).add (he.cos.const_mul u) using 1
    unfold force position
    field_simp
    ring

theorem complete (hk : k ≠ 0) : Complete (force k) := by
  intro x u
  exact ⟨_,_,by simp [position],by simp [velocity],motion hk x u⟩

theorem phase (hk : k ≠ 0) (x u t : ℝ) :
    (complete hk).atTime t (x,u) = (position k x u t,velocity k x u t) := by
  have he := (complete hk).actual (smooth k) (motion hk x u) t
  simpa [Complete.atTime,position,velocity] using he

theorem phase_resonance (hk : k ≠ 0) (hs : sin (k*h) = 0) :
    (complete hk).atTime h = (complete (mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) hk :
      3*k ≠ 0)).atTime h := by
  funext z
  obtain ⟨x,u⟩ := z
  rw [phase hk,phase (mul_ne_zero (by norm_num : (3:ℝ) ≠ 0) hk)]
  unfold position velocity
  rw [mul_assoc 3,cos_three_mul,sin_three_mul,hs]
  rcases sin_eq_zero_iff_cos_eq.mp hs with ha|ha <;> norm_num [ha]

theorem resonant_travel (hk : k ≠ 0) (hs : ∀ t ∈ L, sin (k*t) = 0) :
    travel (force k) L = travel (force (3*k)) L := by
  have hx : 3*k ≠ 0 := mul_ne_zero (by norm_num) hk
  rw [← (complete hk).table (smooth k),← (complete hx).table (smooth (3*k))]
  have he : (complete hk).trials L = (complete hx).trials L := by
    have hf : ((complete hk).trials L).finish = ((complete hx).trials L).finish :=
      funext fun p => congrArg Prod.fst
        (congrFun (phase_resonance hk (hs p.1.val p.1.property)) p.2)
    unfold Complete.trials at *
    simp only at hf
    rw [hf]
  rw [he]

theorem identify (hk : k ≠ 0) (hs : sin (k*h) ≠ 0) (hl : h ∈ closure L)
    {G V : ℝ → ℝ} (hv : Work G V) (he : observation (force k) L = observation G M) :
    force k = G ∧ ∀ x y, potential k y - potential k x = V y - V x := by
  refine identify_of_invariant (complete hk) (smooth k) (work k) hv fun t z => ?_
  let y := ((complete hk).atTime t z).1
  let u := (y-z.1*cos (k*h))*k/sin (k*h)
  have hp : position k z.1 u h = y := by unfold position u; field_simp; ring
  have hh := launch_period (complete hk) (work k) hv hl he (z.1,u)
  rw [phase hk] at hh
  change (potential k - V) (position k z.1 u h) = _ at hh
  rw [hp] at hh
  exact hh

theorem different (hk : k ≠ 0) : force k ≠ force (3*k) := by
  intro he
  have h := congrFun he 1
  unfold force at h
  nlinarith [sq_pos_of_ne_zero hk]

theorem failures_iff (hk : k ≠ 0) : h ∈ failures (force k) ↔ sin (k*h) = 0 := by
  constructor
  · rintro ⟨G,V,L,M,hv,hl,he,hne⟩
    exact by_contra fun hn => hne (identify hk hn hl hv he).1
  · intro hs
    refine ⟨_,_,{h},{h},work (3*k),subset_closure (mem_singleton _),?_,different hk⟩
    unfold observation
    rw [resonant_travel hk (by simpa using hs : ∀ t ∈ ({h} : Set ℝ), sin (k*t) = 0)]

theorem spectrum (hk : k ≠ 0) :
    failures (force k) = range (fun n : ℤ => n*π/k) := by
  ext t
  rw [failures_iff hk,sin_eq_zero_iff]
  exact exists_congr fun n => by rw [div_eq_iff hk,mul_comm t k]

theorem sharp (hk : 0 < k) :
    k * |π/k| = π ∧ π/k ∈ failures (force k) := by
  rw [failures_iff hk.ne',abs_of_pos (div_pos pi_pos hk),mul_div_cancel₀ _ hk.ne']
  exact ⟨rfl,sin_pi⟩

assert_kernel_only sharp
assert_kernel_only work
assert_kernel_only smooth
assert_kernel_only curve
assert_kernel_only motion
assert_kernel_only complete
assert_kernel_only phase
assert_kernel_only phase_resonance
assert_kernel_only resonant_travel
assert_kernel_only identify
assert_kernel_only different
assert_kernel_only failures_iff
assert_kernel_only spectrum

end TetraStereo.Engine.RingSaddle.Passage.Census.Spring
end
