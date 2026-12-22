import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphResults
import TetraStereo.Engine.RingRotorRefFourierTuningPositive

/-! # Retuning a family of possibly non-unit hidden oscillators -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}

namespace ExchangeLaw
open Census

def Turns (A T : X →L[ℝ] X) (h : ℝ) (d : X) : Prop :=
  T d = 0 ∧ ∃ w, Tuning.Negative h w ∧ A d = (-(w^2)) • d

def shared (A T P D : X →L[ℝ] X) (h : ℝ) :=
  Submodule.span ℝ {d | Turns A T h d ∧ Turns P D h d}

omit [FiniteDimensional ℝ X] in
theorem reads (r : Split F U A T) {d : X} (p : Turns A T h d) : Reads F d h (-1) := by
  obtain ⟨hd,w,hw,e⟩ := p
  intro q v m
  have proj (x : X) : ⟪d,F x⟫_ℝ = -(w^2)*⟪d,x⟫_ℝ := by
    rw [r.project d hd,e,real_inner_smul_left]
  have mm := project_motion m proj
  have eq := (mm.unique (Spring.smooth w)
    (Spring.motion hw.1.ne' ⟪d,q 0⟫_ℝ ⟪d,v 0⟫_ℝ)
    (by simp [Spring.position]) (by simp [Spring.velocity]) h).1
  rw [eq,(hw.2 _ _).1,neg_one_mul]

theorem common (r : Split F U A T) (s : Split G V P D)
    (diff : ∀ x, F x - G x ∈ shared A T P D h) : observation F {h} = observation G {h} := by
  let W := shared A T P D h
  have dk : W ≤ LinearMap.ker T.toLinearMap :=
    Submodule.span_le.mpr fun _ m => m.1.1
  have inv : W ≤ W.comap A.toLinearMap := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨w,_,e⟩ := hz.1.2
    change A z ∈ W
    rw [e]
    exact W.smul_mem _ (Submodule.subset_span hz)
  have inv' (z : X) (hz : z ∈ W) : A z ∈ W := inv hz
  have out (x : X) : outside W (F x) = F (outside W x) := by
    have eq : W.starProjection (F x) = A (W.starProjection x) := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (inv' _ (W.starProjection_apply_mem x))
      intro z hz
      have e : ⟪A (W.starProjection x),z⟫_ℝ = ⟪W.starProjection x,A z⟫_ℝ := r.symm _ _
      rw [inner_sub_left,real_inner_comm z (F x),r.project z (dk hz),e,
        real_inner_comm x (A z),← inner_sub_left]
      exact Submodule.starProjection_inner_eq_zero x _ (inv' z hz)
    rw [outside_apply,eq,outside_apply,sub_eq_add_neg x,r.shift _ (by
      rw [map_neg,show T (W.starProjection x) = 0 from dk (W.starProjection_apply_mem x),neg_zero]),
      map_neg,sub_eq_add_neg]
  have project {H : X → X} (he : ∀ x, outside W (H x) = F (outside W x))
      {q v : ℝ → X} (m : Motion H q v) :
      Motion F (outside W ∘ q) (outside W ∘ v) := by
    refine ⟨fun t => (outside W).hasFDerivAt.comp_hasDerivAt t (m.position t),fun t => ?_⟩
    rw [Function.comp_apply,← he]
    exact (outside W).hasFDerivAt.comp_hasDerivAt t (m.velocity t)
  have fix {x y : X} (he : outside W x = outside W y)
      (hs : ∀ z, Turns A T h z → Turns P D h z → ⟪z,x⟫_ℝ = ⟪z,y⟫_ℝ) : x = y := by
    have sub : W ≤ LinearMap.ker (innerSL ℝ (x-y)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro z ⟨u,v⟩
      change ⟪x-y,z⟫_ℝ = 0
      rw [real_inner_comm,inner_sub_right,hs z u v,sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (sub (outside_eq.mp he)))
  apply (r.phase_iff s.complete s.regular s.work).mpr
  intro t ht
  rw [show t = h from ht]
  funext z
  have m := r.complete.run z
  have n := s.complete.run z
  have e := (project out m).unique r.regular
    (project (fun x => (outside_eq.mpr (diff x)).symm.trans (out x)) n)
    (by simp [r.complete.start,s.complete.start]) (by simp [r.complete.start,s.complete.start]) h
  apply Prod.ext
  · apply fix e.1
    intro d u v
    rw [reads r u _ _ m,reads s v _ _ n,r.complete.start,s.complete.start]
  · apply fix e.2
    intro d u v
    rw [(reads r u).velocity m,(reads s v).velocity n,r.complete.start,s.complete.start]

assert_kernel_only Turns
assert_kernel_only shared
assert_kernel_only reads
assert_kernel_only common
end ExchangeLaw
end TetraStereo.Engine.RingSaddle.Passage
end
