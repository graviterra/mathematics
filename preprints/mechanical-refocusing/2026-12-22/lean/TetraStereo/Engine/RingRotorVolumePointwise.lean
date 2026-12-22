import TetraStereo.KernelOnly
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Passing measure preservation through a pointwise limit with an inverse
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Shear

open Set Filter
open scoped Topology


open MeasureTheory
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {f g : X → X}

def Approximates (μ : Measure X) (f : X → X) : Prop :=
  ∃ p : ℕ → X → X, (∀ n, MeasurePreserving (p n) μ μ) ∧
    ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (f z))

theorem Approximates.bound [μ.OuterRegular] (h : Approximates μ f) (S : Set X) :
    μ (f ⁻¹' S) ≤ μ S := by
  obtain ⟨p,hp,ht⟩ := h
  rw [S.measure_eq_iInf_isOpen μ]
  refine le_iInf fun U => le_iInf fun hsub => le_iInf fun hu => ?_
  let T := fun n : ℕ => {z | ∀ m ≥ n, p m z ∈ U}
  have hm : Monotone T := fun _ _ e _ hz m h => hz m (e.trans h)
  have hi : f ⁻¹' S ⊆ ⋃ n, T n := by
    intro z hz
    exact mem_iUnion.mpr (eventually_atTop.1 ((ht z).eventually (hu.mem_nhds (hsub hz))))
  refine (measure_mono hi).trans ?_
  rw [hm.measure_iUnion]
  exact iSup_le fun n => (measure_mono (show T n ⊆ p n ⁻¹' U from
    fun _ hz => hz n le_rfl)).trans ((hp n).measure_preimage_le U)

theorem Approximates.preserves [μ.OuterRegular] (h : Approximates μ f)
    (h' : Approximates μ g) (hg : Function.RightInverse g f)
    (hf : Measurable f) : MeasurePreserving f μ μ := by
  refine ⟨hf,?_⟩
  ext1 S hs
  rw [Measure.map_apply hf hs]
  exact le_antisymm (h.bound S) ((measure_mono
    (show S ⊆ g ⁻¹' (f ⁻¹' S) from fun x hx => show f (g x) ∈ S by rwa [hg x])).trans
      (h'.bound _))


assert_kernel_only Approximates.bound
assert_kernel_only Approximates.preserves

end TetraStereo.Engine.RingSaddle.Passage.Shear
end
