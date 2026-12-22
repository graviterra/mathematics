import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMatchSigns
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Parity of an arbitrary rival's discrepancy

The force difference is constant on fibers of the resonant projection
and intertwines the simultaneous reversal of all sign-changing axes.
No completeness or differentiability of the rival force is used.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h t k : ℝ} {x y d : X}

/-- Possible force discrepancies with the evaluation point held fixed. -/
def missedAt (F : X → X) (L : Set ℝ) (x : X) : Set X :=
  {d | ∃ (G : X → X) (V : X → ℝ) (M : Set ℝ), Work G V ∧
    observation F L = observation G M ∧ F x - G x = d}

def fixedSpace (A T : X →L[ℝ] X) (L : Set ℝ) :=
  resonantSpace A T L ⊓ (flipSpace A T L)ᗮ

/-- Pull a potential back by an affine Euclidean isometry. -/
theorem pull_work (hf : Work F U) (R : X ≃ₗᵢ[ℝ] X) (c : X) :
    Work (fun x => R.symm (F (R x + c))) (fun x => U (R x + c)) := by
  intro x
  have hp := (R.toLinearIsometry.toContinuousLinearMap.hasFDerivAt (x := x)).add_const c
  convert (hf (R x + c)).comp x hp using 1
  apply ContinuousLinearMap.ext
  intro y
  change ⟪-R.symm (F (R x + c)),y⟫_ℝ = ⟪-F (R x + c),R y⟫_ℝ
  rw [inner_neg_left,inner_neg_left,R.symm.inner_map_eq_flip,R.symm_symm]

theorem work_equivariant (hf : Work F U) (R : X ≃ₗᵢ[ℝ] X) (c : X)
    (hu : ∀ x, U (R x + c) = U x) (x : X) : F (R x + c) = R (F x) := by
  have hg := pull_work hf R c
  rw [show (fun x => U (R x + c)) = U from funext hu] at hg
  have he := force_of_gradient hg hf x (by simp)
  exact (R.symm_apply_eq.mp he)

variable [FiniteDimensional ℝ X]

theorem Split.hidden_resonant (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hv : Work G V) (he : observation F L = observation G M) (x : X) :
    F x - G x ∈ resonantSpace A T L := by
  rw [← quiet_eq_resonantSpace r.symm (subset_closure hl) hn]
  exact r.hidden hv he x

theorem Split.potential_outside (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hv : Work G V) (he : observation F L = observation G M)
    (hy : y ∈ (resonantSpace A T L)ᗮ) (x : X) : (U-V) (x+y) = (U-V) x := by
  have hd (s : ℝ) : HasDerivAt (fun a : ℝ => (U-V) (x+a • y)) 0 s := by
    have dp : HasDerivAt (fun a : ℝ => x + a • y) y s := by
      simpa using ((hasDerivAt_id' s).smul_const y).const_add x
    have hp := ((r.work.minus hv) (x+s • y)).comp_hasDerivAt s dp
    simpa only [Function.comp_def,innerSL_apply_apply,inner_neg_left,Pi.sub_apply,
      hy _ (r.hidden_resonant hl hn hv he _),neg_zero] using hp
  have eq := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) 1 0
  simpa using eq

theorem Split.hidden_outside (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hv : Work G V) (he : observation F L = observation G M)
    (hy : y ∈ (resonantSpace A T L)ᗮ) (x : X) : (F-G) (x+y) = (F-G) x :=
  work_equivariant (r.work.minus hv) (LinearIsometryEquiv.refl ℝ X) y
    (r.potential_outside hl hn hv he hy) x

/-- The sampled lag of any reversing mode reverses the entire negative block. -/
theorem Split.potential_flip (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hv : Work G V) (he : observation F L = observation G M) (x : X) :
    (U-V) (((flipSpace A T L)ᗮ).reflection x) = (U-V) x := by
  by_cases hf : ∃ d k, Resonance A T L d k ∧ changesSign L k
  · obtain ⟨e,j,w,t,ht,neg⟩ := hf
    let R := ((flipSpace A T L)ᗮ).reflection
    let y := (r.complete.atTime t (x,0)).1
    have aux : resonantSpace A T L ≤ LinearMap.ker (innerSL ℝ (R x - y)).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro d ⟨k,u⟩
      have read : ⟪d,y⟫_ℝ = Real.cos (k*t) * ⟪d,x⟫_ℝ := by
        have q := (r.axis d k u).reads (u.times t ht) _ _ (r.complete.run (x,0))
        rw [r.complete.start] at q
        exact q
      change ⟪R x - y,d⟫_ℝ = 0
      rw [real_inner_comm,inner_sub_right,read,real_inner_comm (R x) d,R.inner_map_eq_flip]
      by_cases hf' : changesSign L k
      · have sign := (r.same_signs u w (iff_of_true hf' ⟨t,ht,neg⟩) t ht).trans neg
        have hd : d ∈ flipSpace A T L := Submodule.subset_span ⟨k,u,hf'⟩
        have rev : R.symm d = -d :=
          Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg hd
        rw [rev,inner_neg_right,real_inner_comm,sign]
        ring
      · have sign := (Real.sin_eq_zero_iff_cos_eq.mp (u.times t ht)).resolve_right
          (fun p => hf' ⟨t,ht,p⟩)
        have same : R.symm d = d :=
          Submodule.reflection_mem_subspace_eq_self (u.perp_flipSpace r.symm hf')
        rw [same,real_inner_comm,sign,one_mul,sub_self]
    have hy : R x - y ∈ (resonantSpace A T L)ᗮ := by
      intro d hd
      rw [real_inner_comm]
      exact aux hd
    have a := r.potential_outside hl hn hv he hy y
    rw [add_sub_cancel] at a
    exact a.trans (Census.launch_period r.complete r.work hv (subset_closure ht) he (x,0))
  · have hx : x ∈ (flipSpace A T L)ᗮ := by
      have z : flipSpace A T L ≤ ⊥ := by
        refine Submodule.span_le.mpr ?_
        rintro d ⟨k,u,v⟩
        exact False.elim (hf ⟨d,k,u,v⟩)
      rw [bot_unique z]
      simp
    rw [Submodule.reflection_mem_subspace_eq_self hx]

theorem Split.hidden_flip (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hv : Work G V) (he : observation F L = observation G M) (x : X) :
    (F-G) (((flipSpace A T L)ᗮ).reflection x) =
      ((flipSpace A T L)ᗮ).reflection ((F-G) x) := by
  simpa only [add_zero] using work_equivariant (r.work.minus hv)
    ((flipSpace A T L)ᗮ).reflection 0 (fun y => by
      rw [add_zero,r.potential_flip hl hn hv he]) x

theorem Split.missedAt_le (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0) (x : X) :
    missedAt F L x ⊆ (resonantSpace A T L : Set X) := by
  rintro _ ⟨G,V,M,hv,he,rfl⟩
  exact r.hidden_resonant hl hn hv he x

theorem Split.missedAt_fixed_le (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hx : x ∈ (flipSpace A T L)ᗮ) : missedAt F L x ⊆ (fixedSpace A T L : Set X) := by
  rintro _ ⟨G,V,M,hv,he,rfl⟩
  have e := r.hidden_flip hl hn hv he x
  rw [Submodule.reflection_mem_subspace_eq_self hx] at e
  exact ⟨r.hidden_resonant hl hn hv he x,(Submodule.reflection_eq_self_iff _).mp e.symm⟩

assert_kernel_only missedAt
assert_kernel_only fixedSpace
assert_kernel_only pull_work
assert_kernel_only work_equivariant
assert_kernel_only Split.hidden_resonant
assert_kernel_only Split.potential_outside
assert_kernel_only Split.hidden_outside
assert_kernel_only Split.potential_flip
assert_kernel_only Split.hidden_flip
assert_kernel_only Split.missedAt_le
assert_kernel_only Split.missedAt_fixed_le

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
