import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModeSimultaneous

/-!
# Harmonic backgrounds with positive-rest bonds

The detector is the sum of the linear parts of just the positive-rest
bonds. Its kernel is the intersection of their individual bond kernels.
The full linear part also includes an arbitrary self-adjoint background,
which can couple detected and undetected coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set Filter
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h b σ K : ℝ} {q v : ℝ → X} {d : X}

/-- A detector whose kernel carries a purely linear law. -/
structure Split (F : X → X) (U : X → ℝ) (A T : X →L[ℝ] X) : Prop where
  work : Work F U
  regular : ContDiff ℝ 1 F
  tail : ∃ b σ K, Offset F A b ∧ Detects F A T σ K
  project : ∀ d, T d = 0 → ∀ x, ⟪d,F x⟫_ℝ = ⟪A d,x⟫_ℝ
  shift : ∀ d, T d = 0 → ∀ x, F (x+d) = F x + A d

theorem Split.symm (r : Split F U A T) : A.toLinearMap.IsSymmetric := by
  obtain ⟨_,_,_,o,_⟩ := r.tail
  exact o.paired

theorem Split.complete [FiniteDimensional ℝ X] (r : Split F U A T) : Complete F := by
  obtain ⟨_,_,_,o,_⟩ := r.tail
  exact o.complete r.regular

theorem Split.axis (r : Split F U A T) (d : X) (k : ℝ) (m : Resonance A T L d k) :
    Axis F d k := by
  refine ⟨m.unit,m.positive,fun x => ?_,fun x t => ?_⟩
  · rw [r.project d m.dark,m.mode,real_inner_smul_left]
  · rw [r.shift _ (by rw [map_smul,m.dark,smul_zero]),map_smul,m.mode,
      smul_comm,smul_smul,neg_mul,neg_smul,sub_eq_add_neg]

theorem offset_unique {c : ℝ} (o : Offset F A b) (p : Offset F T c) : A = T := by
  ext x
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  obtain ⟨s,hs⟩ := exists_gt ((b+c)/‖A x-T x‖)
  have e : ‖A (s • x)-T (s • x)‖ ≤ b+c := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F (s • x)) _).trans (add_le_add ?_ (p.bound _))
    rw [norm_sub_rev]
    exact o.bound _
  rw [map_smul,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs] at e
  exact ((div_lt_iff₀ hp).mp (hs.trans_le (le_abs_self _))).not_ge e

/-- The force H x comes from this quadratic term. -/
def quadratic (H : X →L[ℝ] X) (x : X) := (-1/2:ℝ) * ⟪H x,x⟫_ℝ

theorem quadratic_work (ha : A.toLinearMap.IsSymmetric) : Work A (quadratic A) := by
  intro x
  convert (((A.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)).const_mul (-1/2:ℝ)) using 1
  apply ContinuousLinearMap.ext
  intro y
  have e : ⟪A y,x⟫_ℝ = ⟪A x,y⟫_ℝ := (ha y x).trans (real_inner_comm _ _)
  simp [e]
  ring

variable {ι Y : Type} [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] (s : Finset ι) (e : ι → Bond X Y) (H : X →L[ℝ] X)

/-- Only the linear part of the bonds with positive rest parameter. -/
def detector : X →L[ℝ] X := ∑ i ∈ s, (e i).linear

def mixed (x : X) := H x + (∑ i ∈ s, (e i).force) x

def energy (x : X) := quadratic H x + (∑ i ∈ s, (e i).energy) x

theorem detector_iff : detector s e d = 0 ↔ ∀ i ∈ s, (e i).J d = 0 := by
  rw [detector,ContinuousLinearMap.sum_apply]
  constructor
  · intro eq
    have h := congrArg (fun x : X => ⟪x,d⟫_ℝ) eq
    simp only [sum_inner,Bond.linear,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
      real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq,
      inner_zero_left] at h
    have hz := (Finset.sum_eq_zero_iff_of_nonpos (s := s) (fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (e i).hk.le)
        (sq_nonneg ‖(e i).J d‖))).mp h
    intro i hi
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hz i hi)).resolve_left
      (neg_ne_zero.mpr (e i).hk.ne')))
  · intro eq
    exact Finset.sum_eq_zero fun i hi => by simp [Bond.linear,eq i hi]

theorem detector_offset : ∃ b, Offset (∑ i ∈ s, (e i).force) (detector s e) b := by
  classical
  unfold detector
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,⟨by simp,by simp⟩⟩
  | @insert i s hi ih =>
    obtain ⟨c,p⟩ := ih
    have o := (e i).offset
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine ⟨(e i).k * (e i).rest * ‖(e i).J.adjoint‖ + c,⟨?_,?_⟩⟩
    · intro x y
      rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_left,
        inner_add_right,o.paired,p.paired]
    · intro x
      rw [Pi.add_apply,ContinuousLinearMap.add_apply,add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add (o.bound x) (p.bound x))

theorem mixed_split (hh : H.toLinearMap.IsSymmetric) :
    Split (mixed s e H) (energy s e H) (H + detector s e) (detector s e) := by
  have net := network s e
  refine ⟨?_,H.contDiff.add net.regular,?_,?_,?_⟩
  · intro x
    rw [mixed,neg_add,map_add]
    exact (quadratic_work hh x).add (net.work x)
  · obtain ⟨B,b',o,g⟩ := net.tail
    obtain ⟨_,p⟩ := detector_offset s e
    have eq := offset_unique o p
    subst B
    obtain ⟨σ',K',test⟩ := g.exists
    refine ⟨b',σ',K',⟨?_,?_⟩,?_⟩
    · intro x y
      have he : ⟪H x,y⟫_ℝ = ⟪x,H y⟫_ℝ := hh x y
      rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_left,
        inner_add_right,he,o.paired]
    · intro x
      rw [mixed,ContinuousLinearMap.add_apply,add_sub_add_left_eq_sub]
      exact o.bound _
    · intro x
      rw [mixed,ContinuousLinearMap.add_apply,add_sub_add_left_eq_sub]
      exact test x
  · intro z hz x
    have hz' := (detector_iff s e).mp hz
    rw [mixed,ContinuousLinearMap.add_apply,hz,add_zero,inner_add_right,← show
      ⟪z,H x⟫_ℝ = ⟪H z,x⟫_ℝ from (hh z x).symm,add_eq_left,Finset.sum_apply,inner_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Bond.force,Bond.linear,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply,inner_add_right,real_inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right,hz' i hi,inner_zero_left,mul_zero,zero_add]
  · intro z hz x
    have hz' := (detector_iff s e).mp hz
    have eq : (∑ i ∈ s, (e i).force) (x+z) = (∑ i ∈ s, (e i).force) x := by
      rw [Finset.sum_apply,Finset.sum_apply]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [Bond.force,Bond.linear,Bond.r,hz' i hi]
    rw [mixed,mixed,map_add,eq,ContinuousLinearMap.add_apply,hz,add_zero,add_right_comm]

assert_kernel_only Split.symm
assert_kernel_only Split.complete
assert_kernel_only Split.axis
assert_kernel_only offset_unique
assert_kernel_only quadratic_work
assert_kernel_only detector_iff
assert_kernel_only detector_offset
assert_kernel_only mixed_split

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
