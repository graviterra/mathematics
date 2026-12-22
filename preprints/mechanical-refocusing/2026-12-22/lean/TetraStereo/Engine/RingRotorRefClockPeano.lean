import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockEnergy

/-!
# Fifth-order agreement of resting positions controls sixth-order energy

The gradient vanishes at the origin. Integrate it along the chord
between the endpoints, taking one power of the amplitude from the
force and the other five from the displacement.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology
open Endpoint Refocus

namespace Clock

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T P J : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {N : ℝ → X → X}
  {L M K : Set ℝ} {h t s k : ℝ} {x y z d : X}


open Radial MeasureTheory

def chord (P : X →L[ℝ] X) (N : ℝ → X → X) (p : ℝ × X × X × X) (a : ℝ) : ℝ :=
  let z := p.2.2.1 + a • (p.2.1 - p.2.2.1)
  ⟪-(P z - p.1^2 • N p.1 z),p.2.2.2⟫_ℝ

theorem chord_cont (c : Cubic F P A T N) :
    Continuous (Function.uncurry (chord P N)) := by
  let z := fun u : (ℝ × X × X × X) × ℝ => u.1.2.2.1 + u.2 • (u.1.2.1-u.1.2.2.1)
  have h : Continuous z := by unfold z; fun_prop
  exact ((P.continuous.comp h).sub ((continuous_fst.fst.pow 2).smul
    (c.regular.comp (continuous_fst.fst.prodMk h)))).neg.inner continuous_fst.snd.snd.snd

def chordMean (P : X →L[ℝ] X) (N : ℝ → X → X) (p : ℝ × X × X × X) :=
  ∫ a in (0:ℝ)..1, chord P N p a

theorem chordMean_cont (c : Cubic F P A T N) : Continuous (chordMean P N) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := chord P N)
  exact chord_cont c

theorem chordMean_eq (c : Cubic F P A T N) (hw : Work F U)
    (ρ : ℝ) (hρ : ρ ≠ 0) (x y : X) :
    chordMean P N (ρ,x,y,(ρ^5)⁻¹ • (ρ • x - ρ • y)) =
      ((ρ^3)⁻¹)^2 * (U (ρ • x) - U (ρ • y)) := by
  let z := fun a : ℝ => y + a • (x-y)
  let p := (ρ,x,y,(ρ^5)⁻¹ • (ρ • x - ρ • y))
  let f := fun a => ((ρ^3)⁻¹)^2 * U (ρ • z a)
  have der (a : ℝ) : HasDerivAt f (chord P N p a) a := by
    have dz : HasDerivAt z (x-y) a := by
      simpa only [one_smul] using ((hasDerivAt_id' a).smul_const (x-y)).const_add y
    have dp : HasDerivAt (fun b => ρ • z b) (ρ • x - ρ • y) a := by
      rw [← smul_sub]
      exact dz.const_smul ρ
    convert ((hw _).comp_hasDerivAt a dp).const_mul (((ρ^3)⁻¹)^2) using 1
    change ⟪-(P (z a) - ρ^2 • N ρ (z a)),(ρ^5)⁻¹ • (ρ • x - ρ • y)⟫_ℝ =
      ((ρ^3)⁻¹)^2 * ⟪-F (ρ • z a),ρ • x - ρ • y⟫_ℝ
    rw [c.expands]
    simp only [inner_neg_left,inner_sub_left,real_inner_smul_left,real_inner_smul_right]
    field_simp
  have hc : Continuous (chord P N p) :=
    (chord_cont c).comp (continuous_const.prodMk continuous_id')
  change (∫ a in (0:ℝ)..1, chord P N p a) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => der a)
    (hc.intervalIntegrable _ _)]
  simp [f,z,mul_sub,smul_sub]

variable [FiniteDimensional ℝ X]

theorem speed_peano (c : Cubic F P A T N) (hc : Complete F)
    (af : AnalyticOnNhd ℝ F univ) (hw : Work F U)
    (he : Tendsto (fun ρ : ℝ => (ρ^5)⁻¹ •
      (posMap hc t (ρ • z,0) - posMap hc s (ρ • z,0))) (𝓝[≠] 0) (𝓝 0)) :
    Tendsto (fun ρ : ℝ => ((ρ^3)⁻¹)^2 * ‖(hc.atTime t (ρ • z,0)).2‖^2 -
      ((ρ^3)⁻¹)^2 * ‖(hc.atTime s (ρ • z,0)).2‖^2) (𝓝[≠] 0) (𝓝 0) := by
  have ct (u : ℝ) : Tendsto (fun ρ => ray hc z ρ u) (𝓝[≠] 0) (𝓝 (ray hc z 0 u)) :=
    ((ray_cont hc af z).comp (continuous_id'.prodMk continuous_const)).continuousWithinAt.tendsto
  have a : Tendsto (fun ρ : ℝ => ρ) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim := ((chordMean_cont c).tendsto _).comp
    (a.prodMk_nhds ((ct t).prodMk_nhds ((ct s).prodMk_nhds he)))
  have zero : chordMean P N (0,ray hc z 0 t,ray hc z 0 s,0) = 0 := by simp [chordMean,chord]
  rw [zero] at lim
  have val := lim.const_mul (-2)
  rw [mul_zero] at val
  apply val.congr'
  filter_upwards [self_mem_nhdsWithin] with ρ hρ
  dsimp only [Function.comp_def]
  rw [ray_exact hc af c.still,ray_exact hc af c.still,
    chordMean_eq c hw ρ (show ρ ≠ 0 from hρ),← ray_exact hc af c.still,
    ← ray_exact hc af c.still]
  have eq := (hc.run (ρ • z,0)).energy hw s t
  simp only [posMap,Complete.atTime,kinetic] at eq ⊢
  linear_combination -2*((ρ^3)⁻¹)^2 * eq

assert_kernel_only chord
assert_kernel_only chord_cont
assert_kernel_only chordMean
assert_kernel_only chordMean_cont
assert_kernel_only chordMean_eq
assert_kernel_only speed_peano

end Clock

end TetraStereo.Engine.RingSaddle.Passage
end
