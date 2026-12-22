import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensus
import Mathlib.Dynamics.Flow
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Exceptional times of a continuous flow

At all but countably many times every invariant observable is invariant
for the whole flow. For an infinite measure the first statement concerns
integrable observables. With a finite measure one can encode arbitrary
real-valued continuous observables by their arctangents.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set MeasureTheory TopologicalSpace Real

variable {X : Type*} [MetricSpace X] [SigmaCompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {φ : Flow ℝ X} {μ : Measure X}

/-- A time at which some integrable function is invariant almost everywhere
despite changing under a different time. -/
def exceptionalLp (φ : Flow ℝ X) (μ : Measure X) :=
  {h : ℝ | ∃ f : X → ℝ, MemLp f 1 μ ∧ f ∘ φ h =ᵐ[μ] f ∧ ∃ t, ¬ f ∘ φ t =ᵐ[μ] f}

theorem countable_lp [IsLocallyFiniteMeasure μ]
    (hp : ∀ t, MeasurePreserving (φ t) μ μ) :
    (exceptionalLp φ μ).Countable := by
  let I := {f : X → ℝ // MemLp f 1 μ}
  let x (i : I) (t : ℝ) := (i.property.comp_measurePreserving (hp t)).toLp _
  have hc (i : I) : Continuous (x i) := by
    let g : C(ℝ × X, X) := ⟨Function.uncurry φ,φ.cont'⟩
    have h : Continuous (fun _ : ℝ => i.property.toLp i.val) := continuous_const
    exact h.compMeasurePreservingLp g.curry.continuous hp ENNReal.one_ne_top
  have hs (i : I) (t s : ℝ) :
      x i (t+s) = Lp.compMeasurePreserving (φ s) (hp s) (x i t) := by
    unfold x
    rw [Lp.toLp_compMeasurePreserving]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => congrArg i.val (φ.map_add t s z))
  have hi (i j : I) (t s : ℝ) : dist (x i (t+s)) (x j s) = dist (x i t) (x j 0) := by
    have hz := hs j 0 s
    rw [zero_add] at hz
    rw [hs,hz]
    exact (Lp.isometry_compMeasurePreserving (hp s)).dist_eq _ _
  letI : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  refine (countable_periods (fun i _ => (hc i).dist continuous_const) hi).mono ?_
  rintro h ⟨f,hf,he,t,ht⟩
  refine ⟨⟨f,hf⟩,?_,t,?_⟩
  · intro u
    rw [add_comm]
    apply MemLp.toLp_congr
    filter_upwards [(hp u).quasiMeasurePreserving.ae_eq he] with z hz
    exact (congrArg f (φ.map_add h u z)).trans hz
  · intro hq
    apply ht
    have ha := (MemLp.toLp_eq_toLp_iff _ _).mp hq
    simpa only [φ.map_zero,Function.comp_id] using ha

/-- An observable can return after this time everywhere on S, yet change
during the intervening flow. -/
def exceptional (φ : Flow ℝ X) (S : Set X) :=
  {h : ℝ | ∃ f : X → ℝ, Continuous f ∧ (∀ z ∈ S, f (φ h z) = f z) ∧
    ∃ t, ∃ z ∈ S, f (φ t z) ≠ f z}

theorem countable_support [IsFiniteMeasure μ]
    (hp : ∀ t, MeasurePreserving (φ t) μ μ) :
    (exceptional φ μ.support).Countable := by
  refine (countable_lp hp).mono ?_
  rintro h ⟨f,hf,he,t,z,hz,ht⟩
  refine ⟨arctan ∘ f,?_,?_,t,?_⟩
  · refine memLp_of_bounded (a := -(π/2)) (b := π/2) ?_
      (continuous_arctan.comp hf).aestronglyMeasurable 1
    exact ae_of_all _ fun y => mem_Icc_of_Ioo (arctan_mem_Ioo (f y))
  · filter_upwards [μ.support_mem_ae] with y hy
    exact congrArg arctan (he y hy)
  · intro ha
    have hc : Continuous (φ t) := φ.continuous continuous_const continuous_id
    have hb := Measure.support_subset_of_isClosed
      (isClosed_eq (hf.comp hc) hf) (μ := μ) (ha.mono fun _ h' => arctan_injective h')
    exact ht (hb hz)

omit [MeasurableSpace X] [BorelSpace X] in
/-- A countable dense subset suffices to detect a nontrivial displacement.
The sets on which periods can be counted may vary with the point. -/
theorem countable_of_dense {D : Set X} (hd : Dense D)
    (hc : ∀ z ∈ D, ∃ S : Set X, z ∈ S ∧ (exceptional φ S).Countable) :
    (exceptional φ univ).Countable := by
  obtain ⟨T,ht,ct,dt⟩ := hd.exists_countable_dense_subset
  choose S hs cs using fun z : T => hc z (ht z.property)
  have : Countable T := ct.to_subtype
  refine (countable_iUnion cs).mono ?_
  rintro h ⟨f,hf,he,t,x,_,hx⟩
  have hk : Continuous (φ t) := φ.continuous continuous_const continuous_id
  obtain ⟨y,hy,hy'⟩ := dt.exists_mem_open
    (isClosed_eq (hf.comp hk) hf).isOpen_compl ⟨x,hx⟩
  exact mem_iUnion.mpr ⟨⟨y,hy⟩,f,hf,fun z _ => he z trivial,t,y,hs _,hy'⟩

/-- The union of the supports of finite invariant measures is dense.
The measures need not be specified in advance or form a countable family. -/
def denseSupports (φ : Flow ℝ X) : Prop :=
  Dense {z : X | ∃ ν : Measure X, IsFiniteMeasure ν ∧
    (∀ t, MeasurePreserving (φ t) ν ν) ∧ z ∈ ν.support}

theorem countable_of_measures (h : denseSupports φ) :
    (exceptional φ univ).Countable := by
  refine countable_of_dense h ?_
  rintro z ⟨ν,hν,hp,hz⟩
  exact ⟨ν.support,hz,countable_support hp⟩

omit [SigmaCompactSpace X] [BorelSpace X] in
theorem of_full_support [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hp : ∀ t, MeasurePreserving (φ t) μ μ) : denseSupports φ :=
  dense_univ.mono fun z _ => ⟨μ,inferInstance,hp,by rw [Measure.support_eq_univ]; trivial⟩

assert_kernel_only countable_lp
assert_kernel_only countable_support
assert_kernel_only countable_of_dense
assert_kernel_only countable_of_measures
assert_kernel_only of_full_support

end TetraStereo.Engine.RingSaddle.Passage.Census
end
