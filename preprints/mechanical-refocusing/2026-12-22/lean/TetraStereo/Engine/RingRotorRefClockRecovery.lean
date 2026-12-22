import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefClockEnergy
import TetraStereo.Engine.RingRotorRefNetworkJet
import Mathlib.Order.Interval.Set.Infinite

/-!
# Recovery of the unknown set of durations

One nonzero active bond suffices. Compactness and empty interior
are required only of the reference duration set. The rival potential
need only be differentiable for recovery of that set.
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

variable [FiniteDimensional ℝ X]

theorem recover_of_active (c : Cubic F P A T N) (r : Split F U A T)
    (af : AnalyticOnNhd ℝ F univ) (ha : ∃ d, T d ≠ 0)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hk : IsCompact (durations L)) (hg : interior (durations L) = ∅)
    (hv : Work G V) (he : observation F L = observation G M) :
    durations L = durations M := by
  have hh : |h| ∈ durations L := subset_closure (mem_image_of_mem _ hl)
  exact recover r af hl hn hk hg
    (separates_of_active c r af hh (abs_ne_zero.mpr hn) ha) hv he

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]
variable (I : Finset ι) (e : ι → Bond X Y) (H : X →L[ℝ] X)

theorem mixed_durations (hh : H.toLinearMap.IsSymmetric) (ha : ∃ i ∈ I, (e i).J ≠ 0)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hk : IsCompact (durations L)) (hg : interior (durations L) = ∅)
    (hv : Work G V) (he : observation (mixed I e H) L = observation G M) :
    durations L = durations M := by
  have active : ∃ d, detector I e d ≠ 0 := by
    obtain ⟨i,hi,hj⟩ := ha
    by_contra! hzero
    exact hj (ContinuousLinearMap.ext fun d => (detector_iff I e).mp (hzero d) i hi)
  exact recover_of_active (mixed_cubic I e H) (mixed_split I e H hh)
    (mixed_analytic I e H) active hl hn hk hg hv he

theorem finite_durations (hh : H.toLinearMap.IsSymmetric) (ha : ∃ i ∈ I, (e i).J ≠ 0)
    (hl : h ∈ L) (hn : h ≠ 0) (hk : (abs '' L).Finite)
    (hv : Work G V) (he : observation (mixed I e H) L = observation G M) :
    abs '' L = durations M := by
  have eq : durations L = abs '' L := hk.isClosed.closure_eq
  have gap : interior (durations L) = ∅ := by
    rw [eq]
    refine Set.eq_empty_of_forall_notMem ?_
    intro u hu
    obtain ⟨a,b,⟨ha,hb⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (mem_interior_iff_mem_nhds.mp hu)
    exact Set.Ioo_infinite (ha.trans hb) (hk.subset hsub)
  exact eq.symm.trans (mixed_durations I e H hh ha hl hn (eq.symm ▸ hk.isCompact) gap hv he)

theorem mixed_phase_iff (hh : H.toLinearMap.IsSymmetric) (ha : ∃ i ∈ I, (e i).J ≠ 0)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hk : IsCompact (durations L)) (hg : interior (durations L) = ∅)
    (hc : Complete G) (hd : ContDiff ℝ 1 G) (hv : Work G V) :
    observation (mixed I e H) L = observation G M ↔ durations L = durations M ∧
      ∀ t ∈ closure (AddSubgroup.closure L : Set ℝ),
        (mixed_split I e H hh).complete.atTime t = hc.atTime t := by
  constructor
  · intro he
    have eq := mixed_durations I e H hh ha hl hn hk hg hv he
    exact ⟨eq,phase (mixed_split I e H hh) hc hd hv he eq⟩
  · rintro ⟨eq,hp⟩
    rw [((mixed_split I e H hh).generated_iff hc hd hv).mpr hp,← observation_durations G L,
      eq,observation_durations]

assert_kernel_only recover_of_active
assert_kernel_only mixed_durations
assert_kernel_only finite_durations
assert_kernel_only mixed_phase_iff

end Clock

end TetraStereo.Engine.RingSaddle.Passage
end
