import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorAsymptoteVirial

/-!
# Virial bounds survive arbitrary finite superposition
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
variable {A T : X →L[ℝ] X} {h s b K σ : ℝ} {p d : X}


/-- A common positive multiplier exists for every finite set of
bonds. A bounded C¹ conservative extra field with virial bounded
below can be included by taking its linear part to be zero. -/
structure Restoring (F : X → X) (U : X → ℝ) : Prop where
  work : Work F U
  regular : ContDiff ℝ 1 F
  tail : ∃ (A : X →L[ℝ] X) (b : ℝ), Offset F A b ∧
    ∀ᶠ σ : ℝ in atTop, ∃ K, Detects F A A σ K

theorem Restoring.zero : Restoring (X := X) 0 0 := by
  refine ⟨?_,contDiff_const,0,0,⟨?_,?_⟩,Eventually.of_forall fun σ => ⟨0,?_⟩⟩
  · intro x
    simpa using (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x)
  · intro x y; simp
  · intro x; simp
  · intro x; simp

theorem Restoring.add (h : Restoring F U) (h' : Restoring G V) :
    Restoring (F+G) (U+V) := by
  obtain ⟨A,b,ha,da⟩ := h.tail
  obtain ⟨T,c,ht,dt⟩ := h'.tail
  have eq (x) : (F+G) x - (A+T) x = F x-A x + (G x-T x) := by
    simp only [Pi.add_apply,ContinuousLinearMap.add_apply]
    abel
  refine ⟨?_,h.regular.add h'.regular,A+T,b+c,⟨?_,?_⟩,?_⟩
  · intro x
    rw [Pi.add_apply,neg_add,map_add]
    exact (h.work x).add (h'.work x)
  · intro x y
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,inner_add_left,inner_add_right,
      ha.paired,ht.paired]
  · intro x
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add (ha.bound _) (ht.bound _))
  filter_upwards [da,dt] with s hd hd'
  obtain ⟨k,hk⟩ := hd
  obtain ⟨l,hl⟩ := hd'
  refine ⟨k+l,fun x => ?_⟩
  rw [eq,inner_add_right,ContinuousLinearMap.add_apply]
  exact (norm_add_le _ _).trans (by linarith only [hk x,hl x])

theorem Restoring.sum {ι : Type} {f : ι → X → X} {u : ι → X → ℝ} (s : Finset ι)
    (hs : ∀ i, Restoring (f i) (u i)) : Restoring (∑ i ∈ s, f i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Restoring.zero (X := X))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hs i).add ih

theorem Restoring.complete [FiniteDimensional ℝ X] (h : Restoring F U) : Complete F := by
  obtain ⟨_,_,o,_⟩ := h.tail
  exact o.complete h.regular

assert_kernel_only Restoring.zero
assert_kernel_only Restoring.add
assert_kernel_only Restoring.sum
assert_kernel_only Restoring.complete

end TetraStereo.Engine.RingSaddle.Passage
end
