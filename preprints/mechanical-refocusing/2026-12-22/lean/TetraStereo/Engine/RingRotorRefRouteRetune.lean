import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteDiagonal

/-!
# Every admissible spring replacement preserves all sampled maps

A symmetric linear correction preserves the split hypotheses. On the
replaced block the new eigenbasis need not agree with the old one.
All its elements give the same sign reading at any given sample.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Endpoint Refocus
open scoped InnerProductSpace Topology

namespace SpringRange
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {A T P S D : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {L : Set ℝ}
  {h t k j : ℝ} {x y z d : X} {E : Submodule ℝ X} {b : Bool}

omit [FiniteDimensional ℝ X] in
theorem add_split (r : Split F U A T) (hd : D.toLinearMap.IsSymmetric) :
    Split (fun x => F x + D x) (U + quadratic D) (A + D) T := by
  refine ⟨?_,r.regular.add D.contDiff,?_,?_,?_⟩
  · intro x
    rw [neg_add,map_add]
    exact (r.work x).add (quadratic_work hd x)
  · obtain ⟨b,σ,K,o,g⟩ := r.tail
    refine ⟨b,σ,K,⟨?_,?_⟩,?_⟩
    · exact r.symm.add hd
    · intro x
      rw [ContinuousLinearMap.add_apply,add_sub_add_right_eq_sub]
      exact o.bound x
    · intro x
      rw [ContinuousLinearMap.add_apply,add_sub_add_right_eq_sub]
      exact g x
  · intro d h x
    rw [ContinuousLinearMap.add_apply,inner_add_left,inner_add_right,r.project d h]
    exact congrArg (_ + ·) (hd d x).symm
  · intro d h x
    rw [r.shift d h,map_add,ContinuousLinearMap.add_apply,add_add_add_comm]

variable {n : ℕ} (B : OrthonormalBasis (Fin n) ℝ E) (f : Fin n → ℝ)

theorem correction_symm (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (e : E = block A T L b) : (correction B f A).toLinearMap.IsSymmetric := by
  have ha : (-(diagonal B f)).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪-diagonal B f x,y⟫_ℝ = ⟪x,-diagonal B f y⟫_ℝ
    rw [inner_neg_left,inner_neg_right]
    exact congrArg Neg.neg (diagonal_symm B f x y)
  exact ha.sub (symm_part r hl hn e)

theorem correction_mem (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (e : E = block A T L b) (x : X) : correction B f A x ∈ E :=
  E.sub_mem (E.neg_mem (diagonal_mem B f x))
    (block_invariant r hl hn e _ (E.starProjection_apply_mem x))

theorem reads_corrected (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (e : E = block A T L b) (hf : ∀ i, f i ∈ spectrum L b)
    (u : Resonance A T L d k) (ht : t ∈ L) :
    Reads (fun x => F x + correction B f A x) d t (Real.cos (k*t)) := by
  have s := add_split r (correction_symm B f r hl hn e)
  rcases dichotomy r e u with ⟨hm,hs⟩|ho
  · apply reads_of_basis B hm
    intro i _
    obtain ⟨j,hj,eq,times,sign⟩ := hf i
    have w : Resonance (A + correction B f A) T L (B i : X) j :=
      ⟨B.inner_eq_one i,quiet_dark hl hn (block_quiet r hl hn e (B i).property),
        hj,by rw [corrected_eigen,eq],times⟩
    rw [s.same_signs u w (hs.trans sign.symm) t ht]
    exact (s.axis _ _ w).reads (times t ht)
  · have w : Resonance (A + correction B f A) T L d k :=
      {u with mode := by rw [ContinuousLinearMap.add_apply,correction_zero B f A ho,
        add_zero,u.mode]}
    exact (s.axis _ _ w).reads (u.times t ht)

theorem observation_corrected (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (e : E = block A T L b) (hf : ∀ i, f i ∈ spectrum L b) :
    observation F L = observation (fun x => F x + correction B f A x) L := by
  have s := add_split r (correction_symm B f r hl hn e)
  have diff (x : X) : F x - (F x + correction B f A x) ∈ quiet A T L := by
    rw [sub_add_cancel_left]
    exact (quiet A T L).neg_mem (block_quiet r hl hn e (correction_mem B f r hl hn e x))
  apply (r.phase_iff s.complete s.regular s.work).mpr
  intro t ht
  funext z
  have mf := r.complete.run z
  have mg := s.complete.run z
  have hd := r.same_outside hl hn diff mf mg
    (by rw [r.complete.start,s.complete.start,sub_self]; exact Submodule.zero_mem _)
    (by rw [r.complete.start,s.complete.start,sub_self]; exact Submodule.zero_mem _) t
  apply Prod.ext
  · apply quiet_ext r.symm hl hn hd.1
    intro d k u
    rw [(r.axis d k u).reads (u.times t ht) _ _ mf,
      reads_corrected B f r hl hn e hf u ht _ _ mg,r.complete.start,s.complete.start]
  · apply quiet_ext r.symm hl hn hd.2
    intro d k u
    rw [((r.axis d k u).reads (u.times t ht)).velocity mf,
      (reads_corrected B f r hl hn e hf u ht).velocity mg,r.complete.start,s.complete.start]

assert_kernel_only add_split
assert_kernel_only correction_symm
assert_kernel_only correction_mem
assert_kernel_only reads_corrected
assert_kernel_only observation_corrected

end SpringRange

end TetraStereo.Engine.RingSaddle.Passage
end
