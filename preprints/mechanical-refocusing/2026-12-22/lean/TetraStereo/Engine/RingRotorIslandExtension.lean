import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorIslandComplete
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Regularization away from a trapped sublevel of a singular potential
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

open Metric
open scoped NNReal
variable {D J : Set X} {B C E : ℝ}

/-- The configuration chart can be local, can exclude a collision
set and can be one component of a dissociating molecular system. -/
structure Island (U : X → ℝ) (D : Set X) (E : ℝ) : Prop where
  region : IsOpen D
  smooth : ∀ x ∈ D, ContDiffAt ℝ 2 U x
  trap : ∃ K : Set X, IsCompact K ∧ K ⊆ D ∧ ∀ x ∈ D, U x < E → x ∈ K

def inside (U : X → ℝ) (D : Set X) (B : ℝ) := {x | x ∈ D ∧ U x < B}

def blend (B E r : ℝ) := Real.smoothTransition ((E-r)/(E-B))

def outside (E : ℝ) (x : X) := E + ‖x‖^2

open Classical in
def extend (U : X → ℝ) (D : Set X) (E B : ℝ) (x : X) :=
  if x ∈ D then blend B E (U x) * U x + (1 - blend B E (U x)) * outside E x
    else outside E x

namespace Island

theorem level (h : Island U D E) (B : ℝ) : IsOpen (inside U D B) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  exact inter_mem (h.region.mem_nhds hx.1)
    ((h.smooth x hx.1).continuousAt (gt_mem_nhds hx.2))

omit [InnerProductSpace ℝ X] in
theorem on_core (hB : B < E) (hx : x ∈ inside U D B) : extend U D E B x = U x := by
  have h : 1 ≤ (E-U x)/(E-B) := (one_le_div (by linarith only [hB])).mpr
    (sub_le_sub_left hx.2.le E)
  simp [extend, hx.1, blend, Real.smoothTransition.one_of_one_le h]

omit [InnerProductSpace ℝ X] in
theorem on_tail (hB : B < E) (hx : x ∉ inside U D E) :
    extend U D E B x = outside E x := by
  by_cases h : x ∈ D
  · have hl : E ≤ U x := le_of_not_gt fun g => hx ⟨h,g⟩
    have hz : (E-U x)/(E-B) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sub_nonneg.mpr hB.le)
    simp [extend,h,blend,Real.smoothTransition.zero_of_nonpos hz]
  · simp [extend,h]

theorem regular (h : Island U D E) (hB : B < E) : ContDiff ℝ 2 (extend U D E B) := by
  have hd : ContDiff ℝ 2 (outside (X := X) E) := contDiff_const.add (contDiff_norm_sq ℝ)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ D
  · have hu := h.smooth x hx
    have ht : ContDiffAt ℝ 2 (fun y => blend B E (U y)) x :=
      Real.smoothTransition.contDiffAt.comp x ((contDiffAt_const.sub hu).div_const (E-B))
    refine ((ht.mul hu).add (((show ContDiffAt ℝ 2 (fun _ : X => (1:ℝ)) x from contDiffAt_const).sub ht).mul hd.contDiffAt)).congr_of_eventuallyEq ?_
    filter_upwards [h.region.mem_nhds hx] with y hy
    simp [extend,hy]
  obtain ⟨K,hk,hkd,hk'⟩ := h.trap
  refine hd.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hk.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from fun g => hx (hkd g))]
    with y hy
  exact on_tail hB fun e => hy (hk' _ e.1 e.2)

theorem confines (h : Island U D E) (hB : B < E) : Confining (extend U D E B) := by
  obtain ⟨K,hk,_,hk'⟩ := h.trap
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn (continuous_id (X := X)).continuousOn
  intro C
  refine ⟨max M (C-E+1),fun x hx => ?_⟩
  by_cases hh : x ∈ inside U D E
  · exact (hm _ (hk' _ hh.1 hh.2)).trans (le_max_left _ _)
  rw [on_tail hB hh, outside] at hx
  exact le_max_of_le_right (by nlinarith only [hx,sq_nonneg (‖x‖-1)])
end Island

assert_kernel_only Island.level
assert_kernel_only Island.on_core
assert_kernel_only Island.on_tail
assert_kernel_only Island.regular
assert_kernel_only Island.confines

end TetraStereo.Engine.RingSaddle.Passage
end
