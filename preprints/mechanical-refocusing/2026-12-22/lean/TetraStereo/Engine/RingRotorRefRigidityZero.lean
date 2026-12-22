import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRigidityDefect

/-! # A strict gap at one point costs positive phase volume -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Antipodal

open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ContDiff ENNReal

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {F : X → X} {U V : X → ℝ} {τ ν E : ℝ}

open scoped symmDiff

theorem coincide (cu : Continuous U) (cv : Continuous V)
    (bu : Bound U τ) (bv : Bound V τ) (ht : 0 < τ)
    (zero : ∀ E : ℝ, 0 < E → (∫ z in shell U E ∆ shell V E, |H V z - E|) ≤ 0) :
    V = U := by
  funext x
  by_contra hne
  let E := (V x + U x)/2
  have hp : 0 < E := by
    unfold E
    rcases lt_or_gt_of_ne hne with h|h <;> linarith [bu.nonneg ht x,bv.nonneg ht x]
  let D := shell U E ∆ shell V E
  have md : MeasurableSet D :=
    (isOpen_lt (H_cont cu) (continuous_const (y := E))).measurableSet.symmDiff
      (isOpen_lt (H_cont cv) (continuous_const (y := E))).measurableSet
  let g := fun z => |H V z - E|
  have cg : Continuous g := ((H_cont cv).sub continuous_const).abs
  have i : IntegrableOn g D volume :=
    ((bu.integrable ht E cg).union (bv.integrable ht E cg)).mono_set symmDiff_subset_union
  have z : D.indicator g =ᵐ[volume] 0 := by
    have h : 0 ≤ D.indicator g := indicator_nonneg fun _ _ => abs_nonneg _
    apply (integral_eq_zero_iff_of_nonneg h (i.integrable_indicator md)).mp
    apply le_antisymm _ (integral_nonneg h)
    rw [integral_indicator md]
    exact zero E hp
  let S := {z | H U z < E ∧ E < H V z} ∪ {z | H V z < E ∧ E < H U z}
  have op : IsOpen S := ((isOpen_lt (H_cont cu) continuous_const).inter
    (isOpen_lt continuous_const (H_cont cv))).union
    ((isOpen_lt (H_cont cv) continuous_const).inter (isOpen_lt continuous_const (H_cont cu)))
  have ne : S.Nonempty := by
    refine ⟨(x,0),?_⟩
    simp [S,H,kinetic,E]
    rcases lt_or_gt_of_ne hne with h|h
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  obtain ⟨y,eq,hy⟩ := (Measure.dense_of_ae z).exists_mem_open op ne
  change D.indicator g y = 0 at eq
  have hy' : y ∈ D := by
    unfold D
    rw [mem_symmDiff]
    rcases hy with ⟨a,b⟩|⟨a,b⟩
    · exact Or.inl ⟨a,not_lt.mpr (le_of_lt b)⟩
    · exact Or.inr ⟨a,not_lt.mpr (le_of_lt b)⟩
  rw [indicator_of_mem hy'] at eq
  unfold g at eq
  rw [abs_eq_zero,sub_eq_zero] at eq
  rcases hy with ⟨a,b⟩|⟨a,b⟩
  · exact (ne_of_gt b) eq
  · exact (ne_of_lt a) eq

assert_kernel_only coincide

end TetraStereo.Engine.RingSaddle.Passage.Antipodal
end
