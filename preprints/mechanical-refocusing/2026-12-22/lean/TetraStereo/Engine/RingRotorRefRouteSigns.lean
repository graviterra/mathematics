import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefDeltaModes
import TetraStereo.Engine.RingRotorRefOrderPointParity
import TetraStereo.Engine.RingRotorRefReachableCompact

/-!
# Pooled legs and the two possible resonant endpoints

Each leg has its own duration and initial velocity. On the common
resonant subspace a leg either preserves all coordinates or reverses
exactly the sign-changing block. The same holds for a finite route.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Endpoint Refocus
open scoped InnerProductSpace Topology

namespace VariableTime
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T D : X →L[ℝ] X} {U : X → ℝ} {F : X → X} {L : Set ℝ}
  {h t k : ℝ} {x y z d p : X} {n m : ℕ}

def leg (F : X → X) (L : Set ℝ) (x y : X) := ∃ t ∈ L, Arrival F |t| x y

def reverses (A T : X →L[ℝ] X) (L : Set ℝ) (t : ℝ) :=
  ∃ d k, Resonance A T L d k ∧ Real.cos (k*t) = -1

theorem leg_symm (F : X → X) (L : Set ℝ) : Symmetric (leg F L) := by
  rintro _ _ ⟨t,ht,e⟩
  exact ⟨t,ht,e.reverse⟩

variable [FiniteDimensional ℝ X]

def flip (A T : X →L[ℝ] X) (L : Set ℝ) := ((flipSpace A T L)ᗮ).reflection

theorem flip_twice (x : X) : flip A T L (flip A T L x) = x :=
  Submodule.reflection_reflection _ x

theorem flip_fixed (hs : ∀ t ∈ L, ¬reverses A T L t) (x : X) : flip A T L x = x := by
  have le : flipSpace A T L ≤ ⊥ := by
    refine Submodule.span_le.mpr ?_
    rintro d ⟨k,u,t,ht,neg⟩
    exact False.elim (hs t ht ⟨d,k,u,neg⟩)
  apply Submodule.reflection_mem_subspace_eq_self
  rw [bot_unique le]
  simp

theorem agree (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (he : ∀ d k, Resonance A T L d k → ⟪d,y⟫_ℝ = ⟪d,x⟫_ℝ) :
    y-x ∈ (quiet A T L)ᗮ := by
  have sub : quiet A T L ≤ LinearMap.ker (innerSL ℝ (y-x)).toLinearMap := by
    rw [quiet_eq_span r.symm hl hn]
    refine Submodule.span_le.mpr ?_
    rintro d ⟨k,u⟩
    change ⟪y-x,d⟫_ℝ = 0
    rw [real_inner_comm,inner_sub_right,he d k u,sub_self]
  exact fun d hd => (real_inner_comm _ _).trans (sub hd)

omit [FiniteDimensional ℝ X] in
theorem arrival_read (r : Split F U A T) (ht : t ∈ L) (a : Arrival F |t| x y)
    (u : Resonance A T L d k) : ⟪d,y⟫_ℝ = Real.cos (k*t) * ⟪d,x⟫_ℝ := by
  obtain ⟨q,v,m,rfl,rfl⟩ := a
  exact (r.axis d k u).reads_absolute (u.times t ht) q v m

theorem arrival_flip (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (ht : t ∈ L) (hr : reverses A T L t) (a : Arrival F |t| x y) :
    y-flip A T L x ∈ (quiet A T L)ᗮ := by
  obtain ⟨e,j,w,neg⟩ := hr
  apply agree r hl hn
  intro d k u
  rw [arrival_read r ht a u,real_inner_comm (flip A T L x) d,
    (flip A T L).inner_map_eq_flip]
  by_cases hf : changesSign L k
  · have sign := (r.same_signs u w (iff_of_true hf ⟨t,ht,neg⟩) t ht).trans neg
    have hd : d ∈ flipSpace A T L := Submodule.subset_span ⟨k,u,hf⟩
    have rev : (flip A T L).symm d = -d :=
      Submodule.reflection_mem_subspace_orthogonal_precomplement_eq_neg hd
    rw [rev,inner_neg_right,real_inner_comm,sign,neg_one_mul]
  · have sign := (Real.sin_eq_zero_iff_cos_eq.mp (u.times t ht)).resolve_right
      (fun p => hf ⟨t,ht,p⟩)
    have fix : (flip A T L).symm d = d :=
      Submodule.reflection_mem_subspace_eq_self (u.perp_flipSpace r.symm hf)
    rw [fix,real_inner_comm,sign,one_mul]

theorem arrival_fixed (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (ht : t ∈ L) (hr : ¬reverses A T L t) (a : Arrival F |t| x y) :
    y-x ∈ (quiet A T L)ᗮ := by
  apply agree r hl hn
  intro d k u
  have sign := (Real.sin_eq_zero_iff_cos_eq.mp (u.times t ht)).resolve_right
    (fun p => hr ⟨d,k,u,p⟩)
  rw [arrival_read r ht a u,sign,one_mul]

omit [FiniteDimensional ℝ X] in
theorem subtract_trans {W : Submodule ℝ X} (a : z-y ∈ W) (b : y-x ∈ W) : z-x ∈ W := by
  simpa only [sub_add_sub_cancel] using W.add_mem a b

theorem flip_preserves (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (hd : y-x ∈ (quiet A T L)ᗮ) : flip A T L y - flip A T L x ∈ (quiet A T L)ᗮ := by
  have sub : flipSpace A T L ≤ quiet A T L := by
    rw [quiet_eq_span r.symm hl hn]
    exact flipSpace_le
  have hv : y-x ∈ (flipSpace A T L)ᗮ := fun d h => hd d (sub h)
  rw [← map_sub,flip,Submodule.reflection_mem_subspace_eq_self hv]
  exact hd

theorem confined (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (a : Legs (leg F L) x n y) :
    y-x ∈ (quiet A T L)ᗮ ∨ y-flip A T L x ∈ (quiet A T L)ᗮ := by
  induction a with
  | stay => exact .inl (by simp)
  | step _ b ih =>
    obtain ⟨t,ht,e⟩ := b
    by_cases hr : reverses A T L t
    · have f := arrival_flip r hl hn ht hr e
      rcases ih with p|p
      · exact .inr (subtract_trans f (flip_preserves r hl hn p))
      · have g := subtract_trans f (flip_preserves r hl hn p)
        rw [flip_twice] at g
        exact .inl g
    · have f := arrival_fixed r hl hn ht hr e
      exact ih.imp (fun p => subtract_trans f p) (fun p => subtract_trans f p)

assert_kernel_only leg
assert_kernel_only reverses
assert_kernel_only leg_symm
assert_kernel_only flip
assert_kernel_only flip_twice
assert_kernel_only flip_fixed
assert_kernel_only agree
assert_kernel_only arrival_read
assert_kernel_only arrival_flip
assert_kernel_only arrival_fixed
assert_kernel_only subtract_trans
assert_kernel_only flip_preserves
assert_kernel_only confined

end VariableTime

end TetraStereo.Engine.RingSaddle.Passage
end
