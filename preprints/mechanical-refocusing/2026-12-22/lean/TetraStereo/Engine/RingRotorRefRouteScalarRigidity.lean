import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteScalarAbel

/-! # Scalar harmonic rigidity from a quantized action derivative -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real MeasureTheory
open scoped Topology

variable {V T A : ℝ → ℝ} {h r a b : ℝ}

theorem amplitude (cv : Continuous V) (v0 : V 0 = 0) (mono : MonotoneOn V (Ici 0))
    (der : ∀ x > 0, ∀ E ∈ Ioo 0 (V x), HasDerivAt (action V x) a E)
    (hr : 0 < r) (pos : 0 < V r) (dv : HasDerivAt V b r) (db : b ≠ 0) :
    2*a*√(V r) = √2*(π/2)*r := by
  have d := (((dv.sqrt pos.ne').pow 3).const_mul ((4/3)*a))
  have i := intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable 0 r)
    cv.aestronglyMeasurable.stronglyMeasurableAtFilter cv.continuousAt
  have e := ((((hasDerivAt_id' r).mul dv).sub i).const_mul (√2*(π/2)))
  have h : (fun x : ℝ => (4/3)*a*(√(V x))^3) =ᶠ[𝓝 r]
      (fun x => (√2*(π/2)) * (x*V x - ∫ y in (0:ℝ)..x, V y)) := by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact abel cv v0 mono hx (der x hx)
  have q := d.unique (e.congr_of_eventuallyEq h)
  norm_num at q
  have s := sqrt_pos.mpr pos
  field_simp at q
  linarith

theorem rigidity (cv : Continuous V) (v0 : V 0 = 0) (ev : ∀ x, V (-x) = V x)
    (mono : StrictMonoOn V (Ici 0)) (dv : ∀ r > 0, ∃ b ≠ 0, HasDerivAt V b r)
    (hh : 0 < h) (grid : ∀ E > 0, ∃ n : ℕ, 0 < n ∧ T E = h/(2*n))
    (der : ∀ r > 0, ∀ E ∈ Ioo 0 (V r), HasDerivAt (action V r) (T E) E) :
    ∃ n : ℕ, 0 < n ∧ ∀ x : ℝ, V x = (n*π/h)^2*x^2/2 := by
  have pos (r : ℝ) (hr : 0 < r) : 0 < V r := v0 ▸ mono self_mem_Ici hr.le hr
  let E₀ := V 1/2
  have p : 0 < E₀ := half_pos (pos 1 one_pos)
  have c (x : ℝ) (hx : 0 < x) (E : ℝ) (hE : E ∈ Ioo 0 (V x)) :
      HasDerivAt (action V x) (T E₀) E := by
    let B := max 1 x
    have hp : 0 < B := hx.trans_le (le_max_right _ _)
    have oc : OrdConnected (T '' Ioo 0 (V B)) := ordConnected_Ioo.image_hasDerivWithinAt
      (f := action V B) (fun t ht => (der B hp t ht).hasDerivWithinAt)
    have iz : E₀ ∈ Ioo 0 (V B) := ⟨p,(half_lt_self (pos 1 one_pos)).trans_le
      (mono.monotoneOn (by simp) hp.le (le_max_left _ _))⟩
    have ie : E ∈ Ioo 0 (V B) := ⟨hE.1,hE.2.trans_le
      (mono.monotoneOn hx.le hp.le (le_max_right _ _))⟩
    have eq := discrete hh _ oc (by rintro _ ⟨u,hu,rfl⟩; exact grid u hu.1)
      (mem_image_of_mem T iz) (mem_image_of_mem T ie)
    rw [eq]; exact der x hx E hE
  obtain ⟨n,hn,eq⟩ := grid E₀ p
  have v (x : ℝ) (hx : 0 < x) : V x = (n*π/h)^2*x^2/2 := by
    obtain ⟨b,db,k⟩ := dv x hx
    have a := amplitude cv v0 mono.monotoneOn c hx (pos x hx) k db
    rw [eq] at a
    have b' : √(V x) = √2*(π/2)*x*n/h := by
      field_simp at a ⊢
      linarith
    rw [← sq_sqrt (pos x hx).le,b']
    simp only [div_pow,mul_pow,sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    ring
  refine ⟨n,hn,fun x => ?_⟩
  rcases lt_trichotomy x 0 with l|e|g
  · simpa [ev] using v (-x) (neg_pos.mpr l)
  · simp [e,v0]
  exact v x g

assert_kernel_only amplitude
assert_kernel_only rigidity

end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
