import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModeRange
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The exact ambiguous schedules for mixed networks

A nondegenerate schedule is ambiguous if and only if one and the same
dark frequency resonates at every surveyed time. Individual exceptional
times form a finite union of grids, together with zero.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set Filter
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h b σ K : ℝ} {q v : ℝ → X} {d : X}

variable {ι Y : Type} [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] (s : Finset ι) (e : ι → Bond X Y) (H : X →L[ℝ] X)

/-- The eigenproblem uses only the harmonic background and the kernels
of the positive-rest bonds. Their positive stiffnesses, positive lengths
and positive smoothing scales do not otherwise enter. -/
def frequencies : Set ℝ :=
  {k | 0 < k ∧ ∃ d : X, d ≠ 0 ∧ H d = (-(k^2)) • d ∧ ∀ i ∈ s, (e i).J d = 0}

omit [FiniteDimensional ℝ Y] in
theorem finite_frequencies : (frequencies s e H).Finite := by
  refine ((Module.End.finite_hasEigenvalue H.toLinearMap).image
    (fun a => Real.sqrt (-a))).subset ?_
  rintro k ⟨hk,d,hd,he,_⟩
  refine ⟨-(k^2),Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr he,hd⟩),?_⟩
  simp only [neg_neg,Real.sqrt_sq hk.le]

theorem frequencies_iff {k : ℝ} :
    (∃ d, Resonance (H+detector s e) (detector s e) L d k) ↔
      k ∈ frequencies s e H ∧ ∀ t ∈ L, Real.sin (k*t) = 0 := by
  constructor
  · rintro ⟨d,m⟩
    have ne : d ≠ 0 := by
      intro hd
      have h := m.unit
      simp [hd] at h
    have eq := m.mode
    rw [ContinuousLinearMap.add_apply,m.dark,add_zero] at eq
    exact ⟨⟨m.positive,d,ne,eq,(detector_iff s e).mp m.dark⟩,m.times⟩
  · rintro ⟨⟨hk,d,hd,he,hj⟩,ht⟩
    have hD := (detector_iff s e).mpr hj
    refine ⟨‖d‖⁻¹ • d,?_,by rw [map_smul,hD,smul_zero],hk,?_,ht⟩
    · have hdn := norm_ne_zero_iff.mpr hd
      rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
      field_simp
    · rw [map_smul,ContinuousLinearMap.add_apply,hD,add_zero,he,smul_comm]

/-- A single frequency must resonate simultaneously. The competitor
is allowed an entirely different schedule. -/
theorem mixed_ambiguous_iff (hh : H.toLinearMap.IsSymmetric)
    (hl : h ∈ closure L) (hn : h ≠ 0) :
    ambiguous (mixed s e H) L ↔ ∃ k ∈ frequencies s e H, ∀ t ∈ L, Real.sin (k*t) = 0 := by
  rw [(mixed_split s e H hh).ambiguity_iff hl hn,exists_comm]
  refine exists_congr fun k => ?_
  rw [frequencies_iff]
  refine and_congr_right fun _ => ⟨fun ht t hm => ht t (subset_closure hm),?_⟩
  intro ht t hm
  exact closure_minimal (s := L) (t := {t : ℝ | Real.sin (k*t) = 0}) (fun u hu => ht u hu)
    (isClosed_eq (by fun_prop) continuous_const) hm

theorem mixed_failure_iff (hh : H.toLinearMap.IsSymmetric) (hn : h ≠ 0) :
    h ∈ Census.failures (mixed s e H) ↔ ∃ k ∈ frequencies s e H, Real.sin (k*h) = 0 := by
  rw [(mixed_split s e H hh).failure_iff hn,exists_comm]
  exact exists_congr fun k => by rw [frequencies_iff]; simp

theorem mixed_spectrum [Nontrivial X] (hh : H.toLinearMap.IsSymmetric) :
    Census.failures (mixed s e H) =
      insert 0 (⋃ k ∈ frequencies s e H, range (fun n : ℤ => n*Real.pi/k)) := by
  ext t
  by_cases ht : t = 0
  · subst t
    refine iff_of_true ?_ (mem_insert _ _)
    have r := mixed_split s e H hh
    have amb : ambiguous (mixed s e H) {0} := by
      rw [ambiguous_iff_missed,r.missed_eq,closure_singleton,
        quiet_trivial_schedule (by simp : ∀ t ∈ ({0} : Set ℝ), t = 0)]
      obtain ⟨x,hx⟩ := exists_ne (0:X)
      exact ⟨x,Submodule.mem_top,hx⟩
    obtain ⟨G,V,M,hv,he,hne⟩ := amb
    exact ⟨G,V,{0},M,hv,subset_closure (mem_singleton _),he,hne⟩
  · rw [mixed_failure_iff s e H hh ht,mem_insert_iff,or_iff_right ht,mem_iUnion]
    refine exists_congr fun k => ?_
    rw [mem_iUnion]
    constructor
    · rintro ⟨hk,hs⟩
      obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hs
      exact ⟨hk,n,(div_eq_iff hk.1.ne').mpr (hn.trans (mul_comm _ _))⟩
    · rintro ⟨hk,n,hn⟩
      exact ⟨hk,Real.sin_eq_zero_iff.mpr ⟨n,((div_eq_iff hk.1.ne').mp hn).trans
        (mul_comm _ _)⟩⟩

assert_kernel_only finite_frequencies
assert_kernel_only frequencies_iff
assert_kernel_only mixed_ambiguous_iff
assert_kernel_only mixed_failure_iff
assert_kernel_only mixed_spectrum

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
