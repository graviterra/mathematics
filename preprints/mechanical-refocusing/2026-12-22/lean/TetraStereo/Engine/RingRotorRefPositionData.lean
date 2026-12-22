import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSeventh

/-!
# A restricted position jet at one resting launch
-/
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped InnerProductSpace Topology ContDiff
open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {h t : ℝ} {hc : Complete F} {hg : Complete G}
  {x y p d : X} {z : X × X} {n : ℕ}
  {A T P H K S : X →L[ℝ] X} {M N : ℝ → X → X}
  {Q R : X × X → X}

/-- Position alone at a fixed lag. Both launch coordinates are still arguments. -/
def posMap (hc : Complete F) (t : ℝ) (z : X × X) : X := (hc.atTime t z).1

theorem posMap_analytic (hc : Complete F) (af : AnalyticOnNhd ℝ F univ) (t : ℝ) :
    AnalyticOnNhd ℝ (posMap hc t) univ :=
  fun z hz => analyticAt_fst.comp (hc.analytic_atTime af t z hz)

section Jet
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Equality through degree n, including the value. -/
def MatchAt (n : ℕ) (f g : E → Y) : Prop :=
  ∀ i ≤ n, iteratedFDeriv ℝ i f 0 = iteratedFDeriv ℝ i g 0

/-- A strip of derivatives varying only the initial position. -/
def AtRest (n : ℕ) (f g : X × X → Y) : Prop :=
  MatchAt n (fun x => f (x,0)) (fun x => g (x,0))

omit [FiniteDimensional ℝ X] in
theorem MatchAt.strip {f g : X × X → Y} (e : MatchAt n f g)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : AtRest n f g := by
  let a := ContinuousLinearMap.inl ℝ X X
  change MatchAt n (f ∘ a) (g ∘ a)
  intro i hi
  rw [a.iteratedFDeriv_comp_right hf 0 (i := i) (by exact mod_cast le_top),a.iteratedFDeriv_comp_right hg 0 (i := i) (by exact mod_cast le_top),
    map_zero,e i hi]

omit [FiniteDimensional ℝ X] in
theorem AtRest.ray {f g : X × X → Y} (e : AtRest n f g)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : X) :
    Tendsto (fun s : ℝ => (s^n)⁻¹ • (f (s • x,0) - g (s • x,0))) (𝓝[≠] 0) (𝓝 0) :=
  jet_sub_ray (f := fun x => f (x,0)) (g := fun x => g (x,0))
    (by fun_prop) (by fun_prop) e x

end Jet

namespace PositionCLM

scoped instance : NormedAddCommGroup (X × X →L[ℝ] X × X →L[ℝ] X) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := X × X) (F := X × X →L[ℝ] X) (σ₁₂ := RingHom.id ℝ)

scoped instance : NormedSpace ℝ (X × X →L[ℝ] X × X →L[ℝ] X) :=
  ContinuousLinearMap.toNormedSpace (E := X × X) (F := X × X →L[ℝ] X) (σ₁₂ := RingHom.id ℝ)

scoped instance : NormedAddCommGroup (X × X →L[ℝ] X × X →L[ℝ] X × X →L[ℝ] X) :=
  ContinuousLinearMap.toNormedAddCommGroup (E := X × X) (F := X × X →L[ℝ] X × X →L[ℝ] X) (σ₁₂ := RingHom.id ℝ)

scoped instance : NormedSpace ℝ (X × X →L[ℝ] X × X →L[ℝ] X × X →L[ℝ] X) :=
  ContinuousLinearMap.toNormedSpace (E := X × X) (F := X × X →L[ℝ] X × X →L[ℝ] X) (σ₁₂ := RingHom.id ℝ)

end PositionCLM

open scoped PositionCLM
/-- At total order j at most three input slots may use velocities.
The three strips overlap. They keep the proof independent of any choice of basis. -/
def SamePositions (Q R : X × X → X) : Prop :=
  MatchAt 3 Q R ∧
  AtRest 6 (fderiv ℝ Q) (fderiv ℝ R) ∧
  AtRest (Y := X × X →L[ℝ] X × X →L[ℝ] X) 5 (fderiv ℝ (fderiv ℝ Q)) (fderiv ℝ (fderiv ℝ R)) ∧
  AtRest (Y := X × X →L[ℝ] X × X →L[ℝ] X × X →L[ℝ] X) 4 (fderiv ℝ (fderiv ℝ (fderiv ℝ Q)))
    (fderiv ℝ (fderiv ℝ (fderiv ℝ R)))

omit [FiniteDimensional ℝ X] in
theorem MatchAt.positions (e : MatchAt 7 Q R)
    (hf : ContDiff ℝ ∞ Q) (hg : ContDiff ℝ ∞ R) : SamePositions Q R := by
  have d := jet_fderiv_eq (n := 6) e
  have b := jet_fderiv_eq (n := 5) d
  have c := jet_fderiv_eq (n := 4) b
  have f₁ := (contDiff_infty_iff_fderiv.mp hf).2
  have g₁ := (contDiff_infty_iff_fderiv.mp hg).2
  have f₂ := (contDiff_infty_iff_fderiv.mp f₁).2
  have g₂ := (contDiff_infty_iff_fderiv.mp g₁).2
  exact ⟨fun i hi => e i (by omega),MatchAt.strip d f₁ g₁,MatchAt.strip b f₂ g₂,
    MatchAt.strip c (contDiff_infty_iff_fderiv.mp f₂).2 (contDiff_infty_iff_fderiv.mp g₂).2⟩

theorem MatchAt.posMap (e : MatchAt n (hc.atTime t) (hg.atTime t))
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ) :
    MatchAt n (posMap hc t) (posMap hg t) := by
  let a := ContinuousLinearMap.fst ℝ X X
  have hf : ContDiff ℝ ∞ (hc.atTime t) := (hc.analytic_atTime af t).contDiff
  have hG : ContDiff ℝ ∞ (hg.atTime t) := (hg.analytic_atTime ag t).contDiff
  change MatchAt n (a ∘ hc.atTime t) (a ∘ hg.atTime t)
  intro i hi
  rw [a.iteratedFDeriv_comp_left (hf.contDiffAt) (i := i) (by exact mod_cast le_top),
    a.iteratedFDeriv_comp_left (hG.contDiffAt) (i := i) (by exact mod_cast le_top),e i hi]

assert_kernel_only posMap
assert_kernel_only posMap_analytic
assert_kernel_only MatchAt
assert_kernel_only AtRest
assert_kernel_only MatchAt.strip
assert_kernel_only AtRest.ray
assert_kernel_only MatchAt.positions
assert_kernel_only MatchAt.posMap

end TetraStereo.Engine.RingSaddle.Passage
end
