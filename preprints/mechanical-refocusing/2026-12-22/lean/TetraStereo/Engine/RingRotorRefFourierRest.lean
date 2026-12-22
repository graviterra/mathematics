import TetraStereo.Engine.RingRotorRefFourierSignal

/-!
# The coefficient at rest from the exact reversal identity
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

def flip (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] : X × X →L[ℝ] X × X :=
  (ContinuousLinearMap.fst ℝ X X).prod (-ContinuousLinearMap.snd ℝ X X)

theorem flip_eq (z : X × X) : flip X z = (z.1,-z.2) := rfl

theorem resting {A T : X × X → X × X} {S : (X × X) →L[ℝ] X × X}
    (p : ∀ x, A (flip X (A x)) = flip X x)
    (q : ∀ x, T (flip X (T x)) = flip X x)
    (l : Leading (fun z => A z - T z) (2*j+3) D)
    (a₁ : Leading (fun z => A z - S z) 3 C)
    (a₂ : Leading (fun z => T z - S z) 3 C)
    (hz : S (a,0) = (a,0)) (hs : ∀ x, S (flip X (A x - T x)) = flip X (A x - T x))
    (hc : Correction C a b)
    (hm : b (fderiv ℝ D (a,0) (0,a)).1 = entry j α)
    (hv : b (D (a,0)).2 = 4*(21*α*π/100)*R j + 6*α*π/25) :
    Scaled (2*j+5) (fun s => b (A (s • a,0) - T (s • a,0)).1) (rest j α) := by
  have t := reversal_identity (ContinuousLinearMap.fst ℝ X X) p q l a₁ a₂ hz
    (by simp [flip_eq]) (fun x => by rw [hs]; rfl)
  have v := scale_drop (n := 2*j+3) (k := 2) t (by decide)
  have w : (D (a,0)).1 = 0 :=
    tendsto_nhds_unique (scale_map (ContinuousLinearMap.fst ℝ X X) (l.ray (a,0))) v
  have r := scale_map b t
  have m := hc.mixed 0 (D (a,0)).2
  rw [orbit_start] at m
  have c := hc.launch 0
  rw [orbit_start,tangent_start,smul_smul] at c
  have e : flip X (C (a,0)) = (3*π) • ((0:X),a) := by
    rw [c,map_smul,flip_eq]
    simp only [Prod.smul_mk,smul_zero,smul_neg]
    congr 1; module
  have f : flip X (D (a,0)) = -((0:X),(D (a,0)).2) := by
    simp [flip_eq,w]
  simp only [e,f,fst_lin,map_neg,map_smul,smul_eq_mul,
    map_add,m.1,hm,hv] at r
  convert r using 1
  · funext s
    simp only [Prod.smul_mk,smul_zero]
  · unfold rest bracket entry
    ring

assert_kernel_only resting

theorem leading_vertical {Y : X → X} (h : Leading (fun x => F x - G x) (2*j+1) Y) :
    Leading (fun z => Flight.field F z - Flight.field G z) (2*j+1)
      (fun z => (0,Y z.1)) := by
  let l := ContinuousLinearMap.fst ℝ X X
  let i := ContinuousLinearMap.inr ℝ X X
  have eq (z : X × X) : Flight.field F z - Flight.field G z = i (F (l z) - G (l z)) := by
    simp [Flight.field,Prod.mk_sub_mk,l,i]
  simp only [eq]
  refine ⟨fun z _ => (i.analyticAt _).comp ((h.orig _ (mem_univ _)).comp (l.analyticAt _)),
    fun z _ => (i.analyticAt _).comp ((h.ana _ (mem_univ _)).comp (l.analyticAt _)),?_,?_⟩
  · intro s z
    simp only [fst_action,h.hom,Prod.smul_mk,smul_zero]
  · have a := (h.err.comp_tendsto (show Tendsto l (𝓝 0) (𝓝 0) by
      simpa only [map_zero] using l.continuous.tendsto 0)).trans
        ((l.isBigO_id _).norm_right.norm_left.pow _)
    refine ((i.isBigO_comp _ _).trans a).congr_left ?_
    intro z
    simp only [Function.comp_apply,map_sub]
    rfl

theorem lift_deriv (af : AnalyticOnNhd ℝ F univ) (hl : fderiv ℝ F 0 = P) :
    fderiv ℝ (Flight.field F) 0 = lift P := by
  have a : HasFDerivAt F P 0 := hl ▸ (af 0 (mem_univ _)).differentiableAt.hasFDerivAt
  change HasFDerivAt F P (ContinuousLinearMap.fst ℝ X X 0) at a
  have d := (ContinuousLinearMap.snd ℝ X X).hasFDerivAt.prodMk
    (a.comp (0:X × X) (ContinuousLinearMap.fst ℝ X X).hasFDerivAt)
  exact d.fderiv

assert_kernel_only leading_vertical
assert_kernel_only lift_deriv
end TetraStereo.Engine.RingSaddle.Passage.Fourier
end
