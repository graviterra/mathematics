import TetraStereo.KernelOnly
import Mathlib.Data.Real.Archimedean
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-!
# Potential from the least launch energies in the two directions
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set


/-- Launch kinetic energies that can carry x to y. The allowed duration
and any reversible path constraints are external to this relation. -/
abbrev Spectrum (X : Type*) := X → X → Set ℝ

variable {X : Type*} {S T : Spectrum X} {U V : X → ℝ} {x y : X} {a : ℝ}

def Edge (S : Spectrum X) (x y : X) := (S x y).Nonempty
def cost (S : Spectrum X) (x y : X) := sInf (S x y)

/-- Reversing a path exchanges its initial and final kinetic energies.
The same path must be admissible in reverse. -/
structure Reversible (S : Spectrum X) (U : X → ℝ) : Prop where
  lower : ∀ x y, BddBelow (S x y)
  turn : ∀ {x y k}, k ∈ S x y → k + U x - U y ∈ S y x

theorem Reversible.back (h : Reversible S U) (e : Edge S x y) : Edge S y x := by
  obtain ⟨k,hk⟩ := e
  exact ⟨_,h.turn hk⟩

theorem Reversible.bound (h : Reversible S U) (e : Edge S x y) :
    cost S y x + U y - U x ≤ cost S x y := by
  refine le_csInf e ?_
  intro k hk
  have hb : cost S y x ≤ k + U x - U y := csInf_le (h.lower _ _) (h.turn hk)
  linarith

/-- Two infima, potentially unattained, recover the change in potential. -/
theorem Reversible.difference (h : Reversible S U) (e : Edge S x y) :
    cost S x y - cost S y x = U y - U x := by
  linarith only [h.bound e,h.bound (h.back e)]

/-- The remaining kinetic spectrum is direction independent. -/
theorem Reversible.excess (h : Reversible S U) (x y : X) (a : ℝ) :
    cost S x y + a ∈ S x y ↔ cost S y x + a ∈ S y x := by
  have aux {x y : X} (hk : cost S x y + a ∈ S x y) : cost S y x + a ∈ S y x := by
    rw [show cost S y x + a = cost S x y + a + U x - U y by
      linarith only [h.difference (x := x) (y := y) ⟨_,hk⟩]]
    exact h.turn hk
  exact ⟨aux,aux⟩


theorem reversible_iff :
    Reversible S U ↔ (∀ x y, BddBelow (S x y)) ∧
      (∀ x y a, cost S x y + a ∈ S x y ↔ cost S y x + a ∈ S y x) ∧
      (∀ x y, Edge S x y → cost S x y - cost S y x = U y - U x) := by
  refine ⟨fun h => ⟨h.lower,h.excess,fun _ _ => h.difference⟩,?_⟩
  rintro ⟨lb,he,hu⟩
  refine ⟨lb,fun {x y k} hk => ?_⟩
  rw [show k + U x - U y = cost S y x + (k - cost S x y) by linarith only [hu x y ⟨k,hk⟩]]
  exact (he _ _ _).mp (by simpa using hk)

/-- The competing table need only cover the edges on which we ask for
differences. Symmetric changes in the two thresholds are irrelevant. -/
def Fits (S T : Spectrum X) : Prop :=
  ∀ x y, Edge S x y →
    Edge T x y ∧ cost S x y - cost S y x = cost T x y - cost T y x

theorem Fits.unchanged (hf : Fits S T) (hs : Reversible S U) (ht : Reversible T V)
    (e : Edge S x y) : U y - V y = U x - V x := by
  obtain ⟨e',h⟩ := hf x y e
  linarith only [hs.difference e,ht.difference e',h]

theorem Reversible.gauge (hs : Reversible S U) :
    Reversible S V ↔ ∀ x y, Edge S x y → U y - V y = U x - V x := by
  refine ⟨fun h _ _ e => Fits.unchanged (fun _ _ h => ⟨h,rfl⟩) hs h e,fun h => ?_⟩
  exact reversible_iff.mpr ⟨hs.lower,hs.excess,fun x y e => by
    linarith only [hs.difference e,h x y e]⟩


assert_kernel_only Reversible.back
assert_kernel_only Reversible.bound
assert_kernel_only Reversible.difference
assert_kernel_only Reversible.excess
assert_kernel_only reversible_iff
assert_kernel_only Fits.unchanged
assert_kernel_only Reversible.gauge

end TetraStereo.Engine.RingSaddle.Passage
end
