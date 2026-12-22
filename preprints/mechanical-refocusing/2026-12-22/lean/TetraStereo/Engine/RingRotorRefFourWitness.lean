import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefFourRest
import TetraStereo.Engine.RingRotorRefRingGerm

/-!
# Simultaneously ambiguous as a field and identified as a ring
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open Refocus MassCycle
open scoped InnerProductSpace Real
open Real (sin cos)
namespace FourSites


theorem oscillates :
    Motion (Stretch.stiffness J bonds) (fun t => sin t • mode) (fun t => cos t • mode) := by
  constructor
  · exact fun t => (Real.hasDerivAt_sin t).smul_const mode
  · intro t
    rw [map_smul,mode_eq,smul_neg,← neg_smul]
    exact (Real.hasDerivAt_cos t).smul_const mode

theorem missed_mode : mode ∈ missed (Stretch.force J bonds) {π} := by
  rw [(Stretch.split J bonds).missed_eq,isClosed_singleton.closure_eq]
  refine ⟨_,_,by simp,by simp,oscillates,?_⟩
  rintro t ht
  rw [mem_singleton_iff.mp ht,abs_of_pos Real.pi_pos]
  simp [inactive]

theorem unrestricted : ambiguous (Stretch.force J bonds) {π} :=
  ambiguous_iff_missed.mpr ⟨mode,missed_mode,mode_ne⟩

/-- This holds at a stationary configuration with four distinct sites,
despite the ambiguity in the unrestricted force class. -/
theorem anchored {q : ZMod 4 → Stretch} {M : Set ℝ}
    (he : SameGerm (Stretch.force J bonds) (Stretch.force J q) {π} M pos) :
    ∀ i, Stretch.Same (bonds i) (q i) :=
  MassCycle.germ_parameters (by decide) (fun _ => by norm_num [unit])
    (a := 0) (by norm_num [bonds]) (subset_closure (mem_singleton π)) Real.pi_pos balanced he

theorem in_graph {q : ZMod 4 → Stretch} {M : Set ℝ}
    (he : SameGerm (Stretch.force J bonds) (Stretch.force J q) {π} M pos) :
    Stretch.force J bonds = Stretch.force J q := by
  have hl : (fun i : ZMod 4 => ((bonds i).pull : ℝ → ℝ)) = (fun i => (q i).pull) :=
    funext fun i => (Stretch.same_iff (Y := ℝ)).mpr (anchored he i)
  exact congrArg (assembled J) hl

end FourSites

assert_kernel_only FourSites.oscillates
assert_kernel_only FourSites.missed_mode
assert_kernel_only FourSites.unrestricted
assert_kernel_only FourSites.anchored
assert_kernel_only FourSites.in_graph

end TetraStereo.Engine.RingSaddle.Passage
end
