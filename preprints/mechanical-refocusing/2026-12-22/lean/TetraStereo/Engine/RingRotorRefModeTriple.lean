import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModeSpectrum

/-!
# Tripling one decoupled frequency preserves the sampled phase maps

The modified force adds a positive semidefinite quadratic spring to a
conservative model. We construct a new motion from each original motion,
keeping both initial data. The entire phase, including the final velocity,
agrees at all the original resonances.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set Filter
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h b σ K : ℝ} {q v : ℝ → X} {d : X}

open Census
variable {k : ℝ}

/-- The force restricted to one coordinate and its response to translating
that coordinate. These conditions make no assumptions about the other modes. -/
structure Axis (F : X → X) (d : X) (k : ℝ) : Prop where
  unit : ⟪d,d⟫_ℝ = 1
  positive : 0 < k
  project : ∀ x, ⟪d,F x⟫_ℝ = -(k^2)*⟪d,x⟫_ℝ
  shift : ∀ x s, F (x + s • d) = F x - (k^2*s) • d

/-- Change in the restoring force from an additional spring. -/
def extra (d : X) (k : ℝ) : X →L[ℝ] X :=
  ((8*k^2) • (innerSL ℝ d)).smulRight d

def triple (F : X → X) (d : X) (k : ℝ) (x : X) := F x - extra d k x

def premium (d : X) (k : ℝ) (x : X) := 4*k^2 * (⟪d,x⟫_ℝ * ⟪d,x⟫_ℝ)

theorem extra_apply (x : X) : extra d k x = (8*k^2*⟪d,x⟫_ℝ) • d := rfl

theorem triple_regular (hf : ContDiff ℝ 1 F) : ContDiff ℝ 1 (triple F d k) :=
  hf.sub (extra d k).contDiff

theorem triple_work (hu : Work F U) : Work (triple F d k) (U + premium d k) := by
  intro x
  have a := (innerSL ℝ d).hasFDerivAt (x := x)
  convert (hu x).add ((a.mul a).const_mul (4*k^2)) using 1
  apply ContinuousLinearMap.ext
  intro y
  simp [triple,extra_apply]
  ring

theorem Axis.triple_force (r : Axis F d k) (x : X) (s : ℝ) :
    triple F d k (x + (s-⟪d,x⟫_ℝ) • d) =
      F x + (Spring.force (3*k) s - Spring.force k ⟪d,x⟫_ℝ) • d := by
  rw [triple,r.shift,extra_apply,inner_add_right,real_inner_smul_right,r.unit,
    sub_eq_add_neg,sub_eq_add_neg,← neg_smul,← neg_smul,add_assoc,← add_smul]
  congr 2
  unfold Spring.force
  ring

/-- Written on global trajectories so completeness of the new force
follows from the same construction. -/
theorem Axis.triple_motion (r : Axis F d k) (m : Motion F q v) :
    ∃ p u, Motion (triple F d k) p u ∧
      ∀ t, Real.sin (k*t) = 0 → p t = q t ∧ u t = v t := by
  let x := ⟪d,q 0⟫_ℝ
  let y := ⟪d,v 0⟫_ℝ
  let a := fun t => ⟪d,q t⟫_ℝ
  let c := fun t => ⟪d,v t⟫_ℝ
  let p := Spring.position (3*k) x y
  let u := Spring.velocity (3*k) x y
  have hk := r.positive.ne'
  have hm : Motion (Spring.force k) a c := project_motion m r.project
  have h3 : 3*k ≠ 0 := mul_ne_zero (by norm_num) hk
  have hp : Motion (Spring.force (3*k)) p u := Spring.motion h3 x y
  refine ⟨fun t => q t + (p t-a t) • d,fun t => v t + (u t-c t) • d,⟨?_,?_⟩,?_⟩
  · intro t
    exact (m.position t).add (((hp.position t).sub (hm.position t)).smul_const d)
  · intro t
    rw [show a t = ⟪d,q t⟫_ℝ from rfl,r.triple_force]
    exact (m.velocity t).add (((hp.velocity t).sub (hm.velocity t)).smul_const d)
  · intro t ht
    have eq := congrFun (Spring.phase_resonance hk ht) (x,y)
    rw [Spring.phase h3,Complete.atTime] at eq
    have run : (Spring.complete hk).flow (x,y) t = (a t,c t) :=
      (Spring.complete hk).actual (Spring.smooth k) hm t
    rw [run] at eq
    have same : (a t,c t) = (p t,u t) := eq
    simp only [Prod.mk.injEq] at same
    simp only [same.1,same.2,sub_self,zero_smul,add_zero,and_self]

theorem Axis.triple_complete (r : Axis F d k) (hc : Complete F) :
    Complete (triple F d k) := by
  intro x y
  obtain ⟨q,v,hq,hv,m⟩ := hc x y
  obtain ⟨p,u,n,e⟩ := r.triple_motion m
  have eq := e 0 (by simp)
  exact ⟨p,u,eq.1.trans hq,eq.2.trans hv,n⟩

theorem Axis.triple_phase (r : Axis F d k) (hc : Complete F)
    (hf : ContDiff ℝ 1 F) (ht : Real.sin (k*h) = 0) :
    hc.atTime h = (r.triple_complete hc).atTime h := by
  funext z
  obtain ⟨p,u,n,e⟩ := r.triple_motion (hc.run z)
  have eq := e 0 (by simp)
  rw [hc.start] at eq
  have g := (r.triple_complete hc).actual (triple_regular hf) n h
  rw [eq.1,eq.2,Prod.mk.eta,(e h ht).1,(e h ht).2,Prod.mk.eta] at g
  exact g.symm

theorem Axis.preserve {e : X} {a : ℝ} (r : Axis F d k) (ho : ⟪d,e⟫_ℝ = 0) :
    Axis (triple F e a) d k := by
  refine ⟨r.unit,r.positive,fun x => ?_,fun x s => ?_⟩
  · rw [triple,extra_apply,inner_sub_right,real_inner_smul_right,ho,mul_zero,sub_zero,r.project]
  · have he : ⟪e,d⟫_ℝ = 0 := (real_inner_comm _ _).trans ho
    rw [triple,r.shift,extra_apply,inner_add_right,real_inner_smul_right,he,mul_zero,add_zero,
      triple,extra_apply]
    abel

assert_kernel_only extra_apply
assert_kernel_only triple_regular
assert_kernel_only triple_work
assert_kernel_only Axis.triple_force
assert_kernel_only Axis.triple_motion
assert_kernel_only Axis.triple_complete
assert_kernel_only Axis.triple_phase
assert_kernel_only Axis.preserve

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
