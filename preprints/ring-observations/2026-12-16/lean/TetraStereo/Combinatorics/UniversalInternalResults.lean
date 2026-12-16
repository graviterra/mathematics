import TetraStereo.Combinatorics.UniversalInternalAnalyticCompiler
import TetraStereo.Combinatorics.UniversalInternalAnalyticProbes
import TetraStereo.Combinatorics.UniversalInternalCommon
import TetraStereo.Combinatorics.UniversalInternalEffective
import TetraStereo.Combinatorics.UniversalInternalPartition
import TetraStereo.Combinatorics.UniversalInternalSampling
import TetraStereo.Combinatorics.UniversalInternalSmoothProbes
import TetraStereo.Combinatorics.UniversalInternalVariation
import TetraStereo.Combinatorics.UniversalInternalCollapse

/-! # Recurrent shapes, arithmetic records and primitive orbit lengths -/
namespace TetraStereo.Combinatorics.Universal.Price.Internal
open Filter Set
open scoped Topology

/-- Direct polynomial tests on the linkage and two-time observations of
one aperiodic state agree on an entire set of parameter labels.
The right hand side still uses an infinite arithmetic decoder. -/
theorem observation_equivalence (K : Set ℝ) :
    (∃ u, SmoothWitness u ∧ readings test (move u) = K) ↔
      ∃ a : Resonance.State, (∀ t : ℝ, 0 < t → Resonance.act t a ≠ a) ∧
        (∀ t ε : ℝ, 0 < ε → Resonance.NearPartial a t ε) ∧
        decoded (Resonance.observed a) = K := by
  rw [smooth_universal,← arithmetic_iff]
  refine ⟨?_,fun ⟨_,_,_,e⟩ => ⟨_,e⟩⟩
  rintro ⟨R,rfl⟩
  obtain ⟨a,h,e,b⟩ := Resonance.effective_storage R
  exact ⟨a,h,b,by rw [e]⟩

assert_kernel_only observation_equivalence
assert_kernel_only legal_iff
assert_kernel_only proper_lengths
assert_kernel_only exact_shape
assert_kernel_only profile
assert_kernel_only third_iff
assert_kernel_only event_third
assert_kernel_only classification
assert_kernel_only vector_classification
assert_kernel_only analytic_classification
assert_kernel_only analytic_readings
assert_kernel_only full_of_analytic_extension
assert_kernel_only universal
assert_kernel_only transfer
assert_kernel_only smooth_universal
assert_kernel_only simultaneous
assert_kernel_only analytic_target_iff
assert_kernel_only omitOne_separates
assert_kernel_only analytic_separation_iff
assert_kernel_only jointTestM_steps
assert_kernel_only joint_smooth
assert_kernel_only separationTestM_steps
assert_kernel_only separate_smooth
assert_kernel_only discreteTestM_steps
assert_kernel_only analyticTestM_iff
assert_kernel_only analyticSeparationTestM_steps
assert_kernel_only analyticSeparationTestM_iff
assert_kernel_only smooth_finite_probe_count
assert_kernel_only finite_reader_count
assert_kernel_only analytic_adaptive_aleph_iff
assert_kernel_only smooth_adaptive_count_iff
assert_kernel_only smooth_adaptive_omission_count_iff
assert_kernel_only uniform_blind
assert_kernel_only rational_returns_iff
assert_kernel_only rational_cluster_iff
assert_kernel_only drifting_windows
assert_kernel_only two_infinite_sites
assert_kernel_only sharp_sites
assert_kernel_only bounded_motion
assert_kernel_only late_iff
assert_kernel_only arithmetic_iff
assert_kernel_only representation
assert_kernel_only common_record
assert_kernel_only three_readings
assert_kernel_only same_class
assert_kernel_only cycle_classification
assert_kernel_only cycle_irreducible_iff_prime
assert_kernel_only scale_log
assert_kernel_only ScaleLength.unique
assert_kernel_only ScaleLength.decompose
assert_kernel_only same_multiple
assert_kernel_only Orbit.composition_add
assert_kernel_only Orbit.composition_le_iff_dvd
assert_kernel_only Orbit.totalLength_injective
assert_kernel_only Orbit.totalLength_log
assert_kernel_only Orbit.totalLength_return_iff
assert_kernel_only Resonance.connected
assert_kernel_only Resonance.joint_continuity
assert_kernel_only Resonance.zero_act
assert_kernel_only Resonance.add_act
assert_kernel_only Resonance.spectrum_iff
assert_kernel_only Resonance.one_orbit
assert_kernel_only Resonance.returning_pure
assert_kernel_only Resonance.cycle_bijective
assert_kernel_only Resonance.member_iff
assert_kernel_only Resonance.period_forced
assert_kernel_only Resonance.return_iff
assert_kernel_only Resonance.six
assert_kernel_only Resonance.physical_iff
assert_kernel_only zeta_defining_series
assert_kernel_only zeta_absolutely_summable
assert_kernel_only Resonance.partition
assert_kernel_only Resonance.zeta
assert_kernel_only Resonance.partition_product
assert_kernel_only Resonance.repetitions
assert_kernel_only Resonance.universal_clock
assert_kernel_only Resonance.approximate_and_exact
assert_kernel_only Resonance.tolerance_iff
assert_kernel_only Resonance.padded_storage
assert_kernel_only Resonance.excursion_iff
assert_kernel_only Resonance.effective
assert_kernel_only Resonance.observed_eq
assert_kernel_only Resonance.effective_storage
assert_kernel_only Resonance.no_uniform
assert_kernel_only Resonance.eventual_collapse
assert_kernel_only Resonance.decoded_collapse
assert_kernel_only Resonance.schedule_collapse
end TetraStereo.Combinatorics.Universal.Price.Internal
