import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalResult
import TetraStereo.Engine.RingRotorRefModalAxisIntegral

/-! # E5a for a single matrix of fourth moments -/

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

/-- The output is equality of the actual scaled measures and labelled
observations. The only linear hypothesis concerns the reference. -/
theorem Axes.certify (ax : Axes J (near I e H) v w d y)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) (ns : 2 ≤ n)
    (hj : ∀ t ∈ L, One (2*n) (posMap (splitField I e H hh).complete |t|)
      (posMap (splitField K f P hp).complete |t|))
    (cap : (∀ i, (I i ∪ K i).card ≤ n) ∨ (∃ r, n = 2*r+1 ∧ ∀ i, (I i).card ≤ r)) :
    observation (field I e H) L = observation (field K f P) L ∧ Same I e K f := by
  obtain ⟨R,hr,cn,eq⟩ := calibrate (I := I) (e := e) hf hh hp hl hn
    (fun t ht => (hj t ht).lower (by omega))
  have strip := (hj h hl).2
  rw [eq h hl] at strip
  have hm := ax.moments he hf hh hr cn hn strip
  have hs : Same I e K f := by
    rcases cap with hc | ⟨r,rfl,hc⟩
    · exact same_two hc hm
    · exact same_one hc hm
  have hfield := field_eq he hf cn hs
  have a := splitField I e H hh
  have b := splitField K f P hp
  refine ⟨position_observation a.complete b.complete a.regular b.regular ?_,hs⟩
  intro t ht
  rw [eq t ht]
  exact (show ∀ (F G : X → X) (f : Complete F) (g : Complete G),
    F = G → posMap f |t| = posMap g |t| from fun _ _ _ _ h => by cases h; rfl)
    _ _ _ _ hfield

/-- At most r scales per pair in each model. The strip has total order
4r+1. No common linearization, spectral separation or pair tests are assumed. -/
theorem Axes.two_sided (ax : Axes J (near I e H) v w d y)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) (hr : 1 ≤ r)
    (cap : ∀ i, (I i).card ≤ r ∧ (K i).card ≤ r) :
    observation (field I e H) L = observation (field K f P) L ↔
      Measured L (4*r) I e K f H P hh hp := by
  refine ⟨fun ho => measured hh hp ho _,fun hj => ?_⟩
  rw [show 4*r = 2*(2*r) by omega] at hj
  exact (ax.certify he hf hh hp hl hn (by omega) hj (Or.inl fun i =>
    (Finset.card_union_le _ _).trans (by obtain ⟨a,b⟩ := cap i; omega))).1

/-- A single cap on the reference. The strip has total order 4r+3. -/
theorem Axes.one_sided (ax : Axes J (near I e H) v w d y)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) (hr : 1 ≤ r)
    (cap : ∀ i, (I i).card ≤ r) :
    observation (field I e H) L = observation (field K f P) L ↔
      Measured L (4*r+2) I e K f H P hh hp := by
  refine ⟨fun ho => measured hh hp ho _,fun hj => ?_⟩
  rw [show 4*r+2 = 2*(2*r+1) by omega] at hj
  exact (ax.certify he hf hh hp hl hn (by omega) hj (Or.inr ⟨r,rfl,cap⟩)).1

assert_kernel_only Axes.certify
assert_kernel_only Axes.two_sided
assert_kernel_only Axes.one_sided
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
