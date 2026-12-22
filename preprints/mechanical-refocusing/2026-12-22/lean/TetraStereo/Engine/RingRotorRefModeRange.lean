import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModeMixed

/-!
# Exact range of the force differences compatible with the observations

Competitors may choose their own schedules and need only be gradients.
One complete C¹ competitor preserves all sampled phase maps and attains
every allowed value as the evaluation point varies.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set Filter
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h b σ K : ℝ} {q v : ℝ → X} {d : X}

/-- The competitor, the schedule and the point where the force
difference is evaluated may all vary. -/
def missed (F : X → X) (L : Set ℝ) : Set X :=
  {d | ∃ (G : X → X) (V : X → ℝ) (M : Set ℝ) (x : X), Work G V ∧
    observation F L = observation G M ∧ F x - G x = d}

def ambiguous (F : X → X) (L : Set ℝ) : Prop :=
  ∃ (G : X → X) (V : X → ℝ) (M : Set ℝ), Work G V ∧
    observation F L = observation G M ∧ F ≠ G

theorem ambiguous_iff_missed : ambiguous F L ↔ ∃ d ∈ missed F L, d ≠ 0 := by
  constructor
  · rintro ⟨G,V,M,hv,he,hn⟩
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
    exact ⟨_,⟨G,V,M,x,hv,he,rfl⟩,sub_ne_zero.mpr hx⟩
  · rintro ⟨_,⟨G,V,M,x,hv,he,rfl⟩,hn⟩
    exact ⟨G,V,M,hv,he,fun eq => hn (sub_eq_zero.mpr (congrFun eq x))⟩

variable [FiniteDimensional ℝ X]

theorem Split.hidden (r : Split F U A T) (hv : Work G V)
    (he : observation F L = observation G M) (x : X) : F x - G x ∈ quiet A T (closure L) := by
  obtain ⟨_,_,_,o,g⟩ := r.tail
  exact hidden_quiet g o r.regular r.work hv he x

theorem quiet_trivial_schedule (hl : ∀ t ∈ L, t = 0) : quiet A T L = ⊤ := by
  refine top_unique fun x _ => ?_
  obtain ⟨w,u,hw,hu,m⟩ := linear_response A x
  exact ⟨w,u,hw,hu,m,fun t ht => by simp [hl t ht,hw]⟩

/-- If there is no nonzero time, the whole space is realizable by
adding a spring with the identity stiffness operator. -/
theorem Split.saturate (r : Split F U A T) (L : Set ℝ) :
    ∃ (G : X → X) (V : X → ℝ) (hg : Complete G) (D : X →L[ℝ] X),
      Work G V ∧ ContDiff ℝ 1 G ∧ D.toLinearMap.IsSymmetric ∧
      (∀ x, 0 ≤ ⟪D x,x⟫_ℝ) ∧ (∀ x, F x - G x = D x) ∧
      LinearMap.range D.toLinearMap = quiet A T (closure L) ∧
      (∀ t ∈ closure L, r.complete.atTime t = hg.atTime t) ∧ travel F L = travel G L := by
  suffices hs : ∃ (G : X → X) (V : X → ℝ) (hg : Complete G) (D : X →L[ℝ] X),
      Work G V ∧ ContDiff ℝ 1 G ∧ D.toLinearMap.IsSymmetric ∧
      (∀ x, 0 ≤ ⟪D x,x⟫_ℝ) ∧ (∀ x, F x - G x = D x) ∧
      LinearMap.range D.toLinearMap = quiet A T (closure L) ∧
      ∀ t ∈ closure L, r.complete.atTime t = hg.atTime t by
    obtain ⟨G,V,hg,D,hv,hd,ha,hp,he,hr,ht⟩ := hs
    exact ⟨G,V,hg,D,hv,hd,ha,hp,he,hr,ht,phase_travel _ _ r.regular hd
      (fun t h => ht t (subset_closure h))⟩
  by_cases nonzero : ∃ h ∈ closure L, h ≠ 0
  · obtain ⟨t,ht,hn⟩ := nonzero
    obtain ⟨G,V,hg,D,hv,hd,ha,hp,he,hr,hq,_⟩ :=
      realize r.symm ht hn r.complete r.regular r.work (r.axis (L := closure L))
    exact ⟨G,V,hg,D,hv,hd,ha,hp,he,hr,hq⟩
  push Not at nonzero
  let I := ContinuousLinearMap.id ℝ X
  have sy : I.toLinearMap.IsSymmetric := fun _ _ => rfl
  have hd : ContDiff ℝ 1 (F-⇑I) := r.regular.sub I.contDiff
  obtain ⟨c,_,_,o,_⟩ := r.tail
  have ho : Offset (F-⇑I) (A-I) c := by
    constructor
    · intro x y
      rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,inner_sub_left,
        inner_sub_right,o.paired]
      rfl
    · intro x
      rw [Pi.sub_apply,ContinuousLinearMap.sub_apply,sub_sub_sub_cancel_right]
      exact o.bound _
  refine ⟨_,_,ho.complete hd,I,r.work.minus (quadratic_work sy),hd,sy,
    fun x => real_inner_self_nonneg,fun x => sub_sub_cancel _ _,?_,?_⟩
  · rw [quiet_trivial_schedule nonzero]
    exact LinearMap.range_eq_top.mpr (fun x => ⟨x,rfl⟩)
  · intro t ht
    rw [nonzero t ht,Complete.at_zero,Complete.at_zero]

theorem Split.missed_eq (r : Split F U A T) (L : Set ℝ) :
    missed F L = (quiet A T (closure L) : Set X) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨G,V,M,x,hv,he,rfl⟩
    exact r.hidden hv he x
  · obtain ⟨G,V,hg,D,hv,_,_,_,he,hr,_,ht⟩ := r.saturate L
    intro d hd
    have hm : d ∈ LinearMap.range D.toLinearMap := by rw [hr]; exact hd
    obtain ⟨x,hx⟩ := hm
    exact ⟨G,V,L,x,hv,by unfold observation; rw [ht],(he x).trans hx⟩

theorem Split.ambiguity_iff (r : Split F U A T) (hl : h ∈ closure L) (hn : h ≠ 0) :
    ambiguous F L ↔ ∃ d k, Resonance A T (closure L) d k := by
  rw [ambiguous_iff_missed,r.missed_eq,quiet_eq_span r.symm hl hn]
  constructor
  · rintro ⟨x,hx,hne⟩
    by_contra no
    have he : {d | ∃ k, Resonance A T (closure L) d k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun d h => no ⟨d,h⟩
    rw [he,Submodule.span_empty] at hx
    exact hne (by simpa using hx)
  · rintro ⟨d,k,m⟩
    refine ⟨d,Submodule.subset_span ⟨k,m⟩,fun hd => ?_⟩
    have e := m.unit
    simp [hd] at e

theorem Split.failure_iff (r : Split F U A T) (hn : h ≠ 0) :
    h ∈ Census.failures F ↔ ∃ d k, Resonance A T {h} d k := by
  constructor
  · rintro ⟨G,V,L,M,hv,hl,he,hne⟩
    obtain ⟨d,k,m⟩ := (r.ambiguity_iff hl hn).mp ⟨G,V,M,hv,he,hne⟩
    exact ⟨d,k,{m with times := by simpa using m.times h hl}⟩
  · intro m
    have hl : h ∈ closure ({h} : Set ℝ) := subset_closure (mem_singleton _)
    obtain ⟨G,V,M,hv,he,hne⟩ := (r.ambiguity_iff hl hn).mpr (by simpa using m)
    exact ⟨G,V,{h},M,hv,hl,he,hne⟩

assert_kernel_only ambiguous_iff_missed
assert_kernel_only Split.hidden
assert_kernel_only quiet_trivial_schedule
assert_kernel_only Split.saturate
assert_kernel_only Split.missed_eq
assert_kernel_only Split.ambiguity_iff
assert_kernel_only Split.failure_iff

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
