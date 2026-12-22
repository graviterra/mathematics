import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGraphOffset

/-! # Changing both harmonic sign blocks without common eigenvectors -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Refocus Endpoint SpringRange
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {F G H : X → X} {U V Z : X → ℝ}
  {A P T D : X →L[ℝ] X} {L : Set ℝ} {h τ : ℝ}

namespace Graph

/-- The admissible squared frequencies are positive. The acceleration
matrix P acts by their negatives. The Boolean flag selects reversing modes. -/
def Allowed (A T : X →L[ℝ] X) (L : Set ℝ) (P : X →L[ℝ] X)
    (S : Bool → Set ℝ) : Prop :=
  ∀ b, (∀ d ∈ block A T L b, P d ∈ block A T L b) ∧
    ∀ d ∈ block A T L b, ⟪d,d⟫_ℝ = 1 → ∀ a : ℝ, P d = a • d → -a ∈ S b

theorem required (r : Split F U A T) (s : Split G V P T)
    (hl : h ∈ L) (hn : h ≠ 0) (ho : observation F L = observation G L) :
    Allowed A T L P (spectrum L) := by
  intro b
  rw [block_eq r s hl hn ho b]
  refine ⟨block_invariant s hl hn rfl,?_⟩
  intro d hd unit a ha
  obtain ⟨k,u⟩ := eigen_resonance s.symm hl hn (block_quiet s hl hn rfl hd) unit ha
  have sign := (dichotomy s (b := b) rfl u).resolve_right
    (fun p => one_ne_zero (unit.symm.trans (p d hd)))
  have eq := congrArg (fun y => ⟪y,d⟫_ℝ) (ha.symm.trans u.mode)
  simp only [real_inner_smul_left,unit,mul_one] at eq
  exact ⟨k,u.positive,by rw [eq,neg_neg],u.times,sign.2⟩

theorem readings (r : Split F U A T) (s : Split G V P T)
    (hl : h ∈ L) (hn : h ≠ 0) (spec : Allowed A T L P (spectrum L))
    {d : X} {k t : ℝ} (u : Resonance A T L d k) (ht : t ∈ L) :
    Reads G d t (Real.cos (k*t)) := by
  classical
  let b := decide (changesSign L k)
  have sign : changesSign L k ↔ b = true := decide_eq_true_iff.symm
  let E := block A T L b
  have hd : d ∈ E := by
    by_cases h : changesSign L k
    · simpa only [E,b,block,decide_eq_true h,if_true] using
        (show d ∈ flipSpace A T L from Submodule.subset_span ⟨k,u,h⟩)
    simp only [E,b,block,decide_eq_false h,Bool.false_eq_true,if_false]
    exact ⟨Submodule.subset_span ⟨k,u⟩,u.perp_flipSpace r.symm h⟩
  have inv : ∀ d ∈ E, P.toLinearMap d ∈ E := (spec b).1
  have sym := s.symm.restrict_invariant inv
  let B := sym.eigenvectorBasis rfl
  apply reads_of_basis B hd
  intro i _
  have hi : (B i : X) ∈ E := (B i).property
  have eig : P (B i : X) = sym.eigenvalues rfl i • (B i : X) :=
    congrArg E.subtype (sym.apply_eigenvectorBasis rfl i)
  obtain ⟨j,hj,e,times,parity⟩ := (spec b).2 _ hi (B.inner_eq_one i) _ eig
  have w : Resonance P T L (B i : X) j :=
    ⟨B.inner_eq_one i,quiet_dark hl hn (block_quiet r hl hn (b := b) rfl hi),hj,
      by rw [eig,← e,neg_neg],times⟩
  rw [s.same_signs u w (sign.trans parity.symm) t ht]
  exact (s.axis _ _ w).reads (times t ht)

theorem sufficient (r : Split F U A T) (s : Split G V P T)
    (hl : h ∈ L) (hn : h ≠ 0) (spec : Allowed A T L P (spectrum L))
    (diff : ∀ x, F x - G x ∈ quiet A T L) :
    observation F L = observation G L := by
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
      readings r s hl hn spec u ht _ _ mg,r.complete.start,s.complete.start]
  · apply quiet_ext r.symm hl hn hd.2
    intro d k u
    rw [((r.axis d k u).reads (u.times t ht)).velocity mf,
      (readings r s hl hn spec u ht).velocity mg,r.complete.start,s.complete.start]

assert_kernel_only Allowed
assert_kernel_only required
assert_kernel_only readings
assert_kernel_only sufficient
end Graph

end TetraStereo.Engine.RingSaddle.Passage
end
