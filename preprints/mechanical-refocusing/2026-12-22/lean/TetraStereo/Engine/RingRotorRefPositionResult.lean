import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPositionTerms
import TetraStereo.Engine.RingRotorRefPositionModes
import TetraStereo.Engine.RingRotorRefSmoothMoment

/-!
# The entire survey from positions through degree seven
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

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {J : ι → X →L[ℝ] Y}
    {e f' : ι → Bond X Y} {I I' : Finset ι} {i : ι}
    {B : X →L[ℝ] X} {Z : ℝ → X → X}

/-- A restricted position jet is sufficient. The first three derivatives use
all launch slots. Higher derivatives need at most three velocity slots.
The pair test does not assume the active graph or the background is known. -/
theorem PairTests.positions [Nontrivial Y] (p : PairTests J)
    (he : ∀ i, (e i).J = J i) (hf : ∀ i, (f' i).J = J i)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) :
    observation (mixed I e H) L = observation (mixed I' f' P) L ↔
      ∀ t ∈ L, SamePositions (posMap (mixed_split I e H hh).complete |t|)
        (posMap (mixed_split I' f' P hp).complete |t|) := by
  have r := mixed_split I e H hh
  have s := mixed_split I' f' P hp
  have a := mixed_analytic I e H
  have b := mixed_analytic I' f' P
  have c := mixed_cubic I e H
  have g := mixed_cubic I' f' P
  constructor
  · intro ho t ht
    have ha : |t| ∈ AddSubgroup.closure L := by
      have hm := AddSubgroup.subset_closure ht
      rcases le_total 0 t with h₁|h₁
      · rwa [abs_of_nonneg h₁]
      · rw [abs_of_nonpos h₁]
        exact (AddSubgroup.closure L).neg_mem hm
    have hv := (r.generated_iff s.complete s.regular s.work).mp ho |t| (subset_closure ha)
    unfold posMap
    rw [hv]
    exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  intro hj
  obtain ⟨hw,hp'⟩ := r.resonance_of_positions s c g a b hl hn hj
  have eq : quiet (H+detector I e) (detector I e) L =
      quiet (P+detector I' f') (detector I' f') L := by
    rw [quiet_eq_span r.symm hl hn,quiet_eq_span s.symm hl hn]
    exact hw
  have dz : ContDiff ℝ 1 (Function.uncurry (fun t x => quintic I e t x - quintic I' f' t x)) :=
    (smooth_quintic I e).sub (smooth_quintic I' f')
  have terms := position_coefficients c g r a s.complete b s.work (mixed_odd I e H)
    hl hn hj (smooth_cubicPart I e) (smooth_cubicPart I' f') dz (fun t x => by
      rw [fifth_expansion I e t,fifth_expansion I' f' t,sub_sub_sub_comm,smul_sub])
  have same := p.hidden_moments he hf (fun d hd =>
    ⟨quiet_dark hl hn hd,quiet_dark hl hn (eq ▸ hd)⟩) (fun x => (terms x).2.1)
    (fun x => (terms x).2.2)
  refine (r.spectral_iff s (subset_closure hl) hn).mpr
    ⟨hw,(p.recovers he hf).mpr same,fun x => ?_,hp'⟩
  have hm := (terms x).1
  rw [same.linearization he hf,quiet_eq_span r.symm hl hn] at hm
  exact hm

assert_kernel_only PairTests.positions

end TetraStereo.Engine.RingSaddle.Passage
end
