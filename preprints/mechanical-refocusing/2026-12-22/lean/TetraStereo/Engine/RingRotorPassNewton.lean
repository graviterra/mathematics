import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorPassLag
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# Pooled kinetic costs of actual Newton trajectories
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


/-- Euclidean coordinates may already incorporate the square roots of the masses. -/
def kinetic (v : X) := ‖v‖^2 / 2

def Work (F : X → X) (U : X → ℝ) : Prop :=
  ∀ x, HasFDerivAt U (innerSL ℝ (-F x)) x

structure Motion (F : X → X) (q v : ℝ → X) : Prop where
  position : ∀ t, HasDerivAt q (v t) t
  velocity : ∀ t, HasDerivAt v (F (q t)) t

def Complete (F : X → X) : Prop :=
  ∀ x u : X, ∃ q v, q 0 = x ∧ v 0 = u ∧ Motion F q v

def travel (F : X → X) (L : Set ℝ) : Spectrum X := fun x y =>
  {k | ∃ q v t, Motion F q v ∧ t ∈ L ∧ q 0 = x ∧ q t = y ∧ kinetic (v 0) = k}

theorem Work.diff (h : Work F U) : Differentiable ℝ U :=
  fun x => (h x).differentiableAt

theorem Motion.shift (h : Motion F q v) (s : ℝ) :
    Motion F (fun t => q (s+t)) (fun t => v (s+t)) := by
  have d (t : ℝ) : HasDerivAt (fun t => s+t) 1 t := (hasDerivAt_id' t).const_add s
  constructor
  · intro t
    simpa [Function.comp_def] using (h.position (s+t)).scomp t (d t)
  · intro t
    simpa [Function.comp_def] using (h.velocity (s+t)).scomp t (d t)

theorem Motion.reverse (h : Motion F q v) (s : ℝ) :
    Motion F (fun t => q (s-t)) (fun t => -v (s-t)) := by
  have d (t : ℝ) : HasDerivAt (fun t => s-t) (-1) t := (hasDerivAt_id' t).const_sub s
  constructor
  · intro t
    simpa [Function.comp_def] using (h.position (s-t)).scomp t (d t)
  · intro t
    simpa [Function.comp_def] using ((h.velocity (s-t)).scomp t (d t)).neg

theorem Motion.energy (h : Motion F q v) (hf : Work F U) (s t : ℝ) :
    kinetic (v t) + U (q t) = kinetic (v s) + U (q s) := by
  have hz (r : ℝ) : HasDerivAt (fun a => kinetic (v a) + U (q a)) 0 r := by
    convert ((h.velocity r).norm_sq.div_const 2).add
      ((hf (q r)).comp_hasDerivAt r (h.position r)) using 1
    simp only [innerSL_apply_apply,inner_neg_right,real_inner_comm (v r)]
    ring
  exact is_const_of_deriv_eq_zero (fun r => (hz r).differentiableAt)
    (fun r => (hz r).deriv) t s

theorem travel_nonneg (x y : X) (a : ℝ) (ha : a ∈ travel F L x y) : 0 ≤ a := by
  obtain ⟨q,v,t,_,_,_,_,rfl⟩ := ha
  unfold kinetic
  positivity

theorem Work.reverse (hf : Work F U) (L : Set ℝ) : Reversible (travel F L) U := by
  constructor
  · exact fun x y => ⟨0,fun a h => travel_nonneg x y a h⟩
  · rintro _ _ _ ⟨q,v,t,h,ht,rfl,rfl,rfl⟩
    refine ⟨_,_,t,h.reverse t,ht,by simp,by simp,?_⟩
    have e := h.energy hf 0 t
    simp only [sub_zero,kinetic,norm_neg] at *
    linarith only [e]

theorem Complete.covers (h : Complete F) (L : Set ℝ) : Covers (travel F L) L := by
  intro x u
  obtain ⟨q,v,hq,hv,run⟩ := h x u
  refine ⟨q,hq,hv ▸ run.position 0,continuous_iff_continuousAt.mpr
    (fun t => (run.position t).continuousAt),?_⟩
  exact fun t s hs => ⟨_,_,_,s,run.shift t,hs,by simp,rfl,rfl⟩


assert_kernel_only Work.diff
assert_kernel_only Motion.shift
assert_kernel_only Motion.reverse
assert_kernel_only Motion.energy
assert_kernel_only travel_nonneg
assert_kernel_only Work.reverse
assert_kernel_only Complete.covers

end TetraStereo.Engine.RingSaddle.Passage
end
