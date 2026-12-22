import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusIndex
import TetraStereo.Engine.RingRotorCensusGeneric
import TetraStereo.Engine.RingRotorCensusNorm

/-!
# A sharp single-time guarantee from an upper bound on potential curvature

If the force derivative has quadratic form bounded below by -k² times
the squared norm, every nonzero lag of length less than π/k is regular.
Only a one-sided bound is needed. With k = 0 all nonzero lags qualify.
The pointwise guarantee uses just the curvature on a single flight.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Real
open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {U V : X → ℝ} {F G : X → X} {L M : Set ℝ}
  {k h B C : ℝ} {z : X × X} {x : X} {A D : Set X}

def curvature (F : X → X) (k : ℝ) (x : X) :=
  ∀ u : X, -(k^2) * ‖u‖^2 ≤ ⟪u,fderiv ℝ F x u⟫_ℝ

/-- Direct comparison of two motions requires only the chord inequality
along the two trajectories, without force differentiability. -/
theorem same_launch {q r v w : ℝ → X}
    (hq : Motion F q v) (hr : Motion F r w) (hk : 0 ≤ k) (hh : k*|h| < π) (hn : h ≠ 0)
    (ha : ∀ t ∈ uIcc 0 h, -(k^2)*‖q t-r t‖^2 ≤ ⟪q t-r t,F (q t)-F (r t)⟫_ℝ)
    (h₀ : q 0 = r 0) (h₁ : q h = r h) : v 0 = w 0 := by
  refine sub_eq_zero.mp (zero_velocity (x := q-r) (y := v-w)
    (a := fun t => F (q t)-F (r t)) ?_ ?_ ha hk hh hn
    (sub_eq_zero.mpr h₀) (sub_eq_zero.mpr h₁))
  · exact fun t _ => (hq.position t).sub (hr.position t)
  · exact fun t _ => (hq.velocity t).sub (hr.velocity t)

variable [FiniteDimensional ℝ X]

theorem regular_of_curvature (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hk : 0 ≤ k) (hh : k*|h| < π) (hn : h ≠ 0)
    (ha : ∀ t ∈ uIcc 0 h, curvature F k (hc.atTime t z).1) :
    h ∉ conjugate (jacobian hc z) := by
  rintro ⟨u,hu,he⟩
  have hw := (linearization hc hd z).1
  have hz := zero_velocity (fun t _ => hw.velocity hd (0,u) t)
    (fun t _ => hw.acceleration hd (0,u) t) (fun t ht => ha t ht _)
    hk hh hn (by rw [hw.start]; rfl) he
  have hu' : u = 0 := by simpa [hw.start] using hz
  simp [hu'] at hu

theorem safe (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hk : 0 ≤ k) (hh : k*|h| < π) (hn : h ≠ 0)
    (ha : ∀ y, curvature F k y) : h ∉ exceptions hc := by
  rintro ⟨f,C,_,_,w,hw,hp⟩
  exact regular_of_curvature hc hd hk hh hn (z := w) (fun _ _ => ha _)
    (hp.self_of_nhds hw)

theorem curvature_visible (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hk : 0 ≤ k) (hh : k*|h| < π) (hn : h ≠ 0)
    (ha : ∀ t ∈ uIcc 0 h, curvature F k (hc.atTime t z).1) (hl : h ∈ closure L)
    (he : capped F L B = capped G M B)
    (h₁ : kinetic z.2 < B) (h₂ : kinetic (hc.atTime h z).2 < B) : F z.1 = G z.1 :=
  regular_visible hc hd hu hv (regular_of_curvature hc hd hk hh hn ha) hl he h₁ h₂

theorem curvature_identify (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hk : 0 ≤ k) (hh : k*|h| < π) (hn : h ≠ 0)
    (ha : ∀ y, curvature F k y) (hl : h ∈ closure L)
    (he : observation F L = observation G M) : F = G ∧ ∀ x y, U y - U x = V y - V x :=
  generic hc hd hu hv (safe hc hd hk hh hn ha) hl he

theorem curvature_norm (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hu : Work F U) (hv : Work G V) (hk : 0 ≤ k) (hh : k*|h| < π) (hn : h ≠ 0)
    (ha : ∀ y, curvature F k y) (hl : h ∈ closure L)
    (ho : IsOpen A) (ho' : IsOpen D) (hc' : Convex ℝ D) (hp : 0 ≤ C)
    (hs : D ⊆ visible hc h A B) :
    Costs (limit (travel F L)) A D B C V ↔ ∀ x ∈ D, ‖F x - G x‖ ≤ C :=
  force_norm_from hc hd hu hv (safe hc hd hk hh hn ha) hl ho ho' hc' hp hs

assert_kernel_only same_launch
assert_kernel_only regular_of_curvature
assert_kernel_only safe
assert_kernel_only curvature_visible
assert_kernel_only curvature_identify
assert_kernel_only curvature_norm

end TetraStereo.Engine.RingSaddle.Passage.Census
end
