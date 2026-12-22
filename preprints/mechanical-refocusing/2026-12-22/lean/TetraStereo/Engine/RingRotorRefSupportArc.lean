import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportEndpoint

/-!
# Reversal and gluing for scalar motions on closed sets
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff



variable {f V q v : ℝ → ℝ} {T a h t x : ℝ}
    {s r : Set ℝ} {Q R : ℝ → ℝ}

def Arc (f q v : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt q (v t) s t ∧ HasDerivWithinAt v (f (q t)) s t

theorem Quarter.arc (Q : Quarter f q v T a) (hw : Work f V)
    (en : ∀ t ∈ Icc 0 T, (v t)^2/2 + V (q t) = V a) : Arc f q v (Icc 0 T) := by
  intro t ht
  rcases ht.2.eq_or_lt with e|l
  · subst t
    have d := Q.derivatives hw en
    exact ⟨d.1.mono Icc_subset_Iic_self,d.2.mono Icc_subset_Iic_self⟩
  exact ⟨(Q.dq t ⟨ht.1,l⟩).hasDerivWithinAt,(Q.dv t ⟨ht.1,l⟩).hasDerivWithinAt⟩

theorem Arc.congr (m : Arc f q v s) (e : EqOn Q q s) (d : EqOn R v s) : Arc f Q R s := by
  intro t ht
  rw [e ht,d ht]
  exact ⟨(m t ht).1.congr_of_mem (fun _ h => e h) ht,
    (m t ht).2.congr_of_mem (fun _ h => d h) ht⟩

theorem Arc.union (m : Arc f q v s) (n : Arc f q v r)
    (cs : IsClosed s) (cr : IsClosed r) : Arc f q v (s ∪ r) := by
  intro t ht
  by_cases hs : t ∈ s
  · by_cases hr : t ∈ r
    · exact ⟨(m t hs).1.union (n t hr).1,(m t hs).2.union (n t hr).2⟩
    have u : s ∈ 𝓝[s ∪ r] t := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (cr.isOpen_compl.mem_nhds hr)] with _ hm he using hm.resolve_right he
    exact ⟨(m t hs).1.mono_of_mem_nhdsWithin u,(m t hs).2.mono_of_mem_nhdsWithin u⟩
  have hr := ht.resolve_left hs
  have u : r ∈ 𝓝[s ∪ r] t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (cs.isOpen_compl.mem_nhds hs)] with _ hm he using hm.resolve_left he
  exact ⟨(n t hr).1.mono_of_mem_nhdsWithin u,(n t hr).2.mono_of_mem_nhdsWithin u⟩

theorem Arc.reverse (m : Arc f q v s) (b : ℝ) (mp : MapsTo (fun t => b-t) r s) :
    Arc f (fun t => q (b-t)) (fun t => -v (b-t)) r := by
  intro t ht
  have d : HasDerivWithinAt (fun t => b-t) (-1) r t :=
    ((hasDerivAt_id' t).const_sub b).hasDerivWithinAt
  constructor
  · simpa [Function.comp_def] using (m _ (mp ht)).1.comp t d mp
  simpa [Function.comp_def] using ((m _ (mp ht)).2.comp t d mp).neg

theorem Arc.neg (m : Arc f q v s) (odd : ∀ x, f (-x) = -f x) :
    Arc f (fun t => -q t) (fun t => -v t) s :=
  fun t ht => ⟨(m t ht).1.neg,by rw [odd]; exact (m t ht).2.neg⟩

theorem Arc.shift (m : Arc f q v s) (b : ℝ) (mp : MapsTo (fun t => t+b) r s) :
    Arc f (fun t => q (t+b)) (fun t => v (t+b)) r := by
  intro t ht
  have d : HasDerivWithinAt (fun t => t+b) 1 r t :=
    ((hasDerivAt_id' t).add_const b).hasDerivWithinAt
  constructor
  · simpa [Function.comp_def] using (m _ (mp ht)).1.comp t d mp
  simpa [Function.comp_def] using (m _ (mp ht)).2.comp t d mp

theorem Arc.global (m : Arc f q v univ) : Motion f q v :=
  ⟨fun t => hasDerivWithinAt_univ.mp (m t (mem_univ _)).1,
    fun t => hasDerivWithinAt_univ.mp (m t (mem_univ _)).2⟩

assert_kernel_only Arc
assert_kernel_only Quarter.arc
assert_kernel_only Arc.congr
assert_kernel_only Arc.union
assert_kernel_only Arc.reverse
assert_kernel_only Arc.neg
assert_kernel_only Arc.shift
assert_kernel_only Arc.global



end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
