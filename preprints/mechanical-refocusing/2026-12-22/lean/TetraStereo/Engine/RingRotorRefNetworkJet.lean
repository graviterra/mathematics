import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefBondJet
import TetraStereo.Engine.RingRotorRefOrders
import TetraStereo.Engine.RingRotorRefBinary

/-!
# Every smooth mixed bond network has the signed cubic expansion
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}

open MeasureTheory
variable {s : ℝ}

variable {P : X →L[ℝ] X} {N : ℝ → X → X}

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]
variable (I : Finset ι) (e : ι → Bond X Y) (H : X →L[ℝ] X)


def nearMatrix : X →L[ℝ] X := H + ∑ i ∈ I, (e i).near

def cubicPart (s : ℝ) (y : X) : X := ∑ i ∈ I, (e i).remainder s y

theorem mixed_analytic : AnalyticOnNhd ℝ (mixed I e H) univ :=
  fun y h => (H.analyticAt y).add (network_analytic I e y h)

theorem network_quartic (x : X) :
    ⟪x,cubicPart I e 0 x⟫_ℝ =
    ∑ i ∈ I, (e i).k*(e i).rest/(2*(e i).a^3)*‖(e i).J x‖^4 := by
  simp only [cubicPart,inner_sum,Bond.quartic]

theorem mixed_cubic :
    Cubic (mixed I e H) (nearMatrix I e H) (H + detector I e) (detector I e)
      (cubicPart I e) := by
  constructor
  · exact continuous_finset_sum I (fun i _ => (e i).continuous_remainder)
  · intro s y
    simp only [mixed,nearMatrix,cubicPart,Finset.sum_apply,Bond.scaled_force,
      Finset.sum_sub_distrib,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
      smul_add,map_smul,Finset.smul_sum,add_sub_assoc]
  · intro x
    rw [cubicPart,inner_sum]
    exact Finset.sum_nonneg fun i _ => (e i).quartic_nonneg x
  · intro x h
    rw [cubicPart,inner_sum] at h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (s := I)
      (fun i _ => (e i).quartic_nonneg x)).mp h
    exact (detector_iff I e).mpr fun i hi => ((e i).quartic_zero x).mp (hz i hi)
  · intro x hx
    rw [nearMatrix,ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.add_apply,hx,add_zero]
    have he := (detector_iff I e).mp hx
    exact congrArg (H x + ·) (Finset.sum_eq_zero fun i hi =>
      by simp [Bond.near,Bond.linear,he i hi]) |>.trans (add_zero _)

assert_kernel_only mixed_analytic
assert_kernel_only network_quartic
assert_kernel_only mixed_cubic

end TetraStereo.Engine.RingSaddle.Passage
end
