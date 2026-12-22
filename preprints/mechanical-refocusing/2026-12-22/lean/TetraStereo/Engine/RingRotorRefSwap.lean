import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefBinary

/-!
# Changing a harmonic coordinate while preserving the full sampled phase
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}


open Census
variable {j : ℝ}

omit [FiniteDimensional ℝ X] in
theorem replace_force (ax : Axis G d j)
    (he : ∀ x, G x = F x + ((k^2-j^2)*⟪d,x⟫_ℝ) • d) (x : X) (a : ℝ) :
    G (x + (a-⟪d,x⟫_ℝ) • d) =
      F x + (Spring.force j a - Spring.force k ⟪d,x⟫_ℝ) • d := by
  rw [ax.shift,he,sub_eq_add_neg,← neg_smul,add_assoc,← add_smul]
  congr 2
  unfold Spring.force
  ring

omit [FiniteDimensional ℝ X] in
/-- The two changed frequencies need only have matching half-period parity. -/
theorem replace_phase (r : Axis F d k) (a : Axis G d j) (hc : Complete F) (hg : Complete G)
    (hf : ContDiff ℝ 1 G) (he : ∀ x, G x = F x + ((k^2-j^2)*⟪d,x⟫_ℝ) • d)
    (hs : Real.sin (k*h) = 0) (ht : Real.sin (j*h) = 0)
    (hp : Real.cos (k*h) = Real.cos (j*h)) : hc.atTime h = hg.atTime h := by
  funext z
  let q := fun t => (hc.flow z t).1
  let v := fun t => (hc.flow z t).2
  have m : Motion F q v := hc.run z
  let x := ⟪d,q 0⟫_ℝ
  let y := ⟪d,v 0⟫_ℝ
  let Q := fun t => ⟪d,q t⟫_ℝ
  let V := fun t => ⟪d,v t⟫_ℝ
  let p := Spring.position j x y
  let u := Spring.velocity j x y
  have mm : Motion (Spring.force k) Q V := project_motion m r.project
  have mj : Motion (Spring.force j) p u := Spring.motion a.positive.ne' x y
  have mg : Motion G (fun t => q t + (p t-Q t) • d)
      (fun t => v t + (u t-V t) • d) := by
    constructor
    · intro t
      exact (m.position t).add (((mj.position t).sub (mm.position t)).smul_const d)
    · intro t
      rw [show Q t = ⟪d,q t⟫_ℝ from rfl,replace_force a he]
      exact (m.velocity t).add (((mj.velocity t).sub (mm.velocity t)).smul_const d)
  have hx : p h = Q h := by
    have e := r.reads hs _ _ m
    simp only [p,Spring.position,ht,mul_zero,add_zero,x,Q,e,hp]
    ring
  have hv : u h = V h := by
    have e := (r.reads hs).velocity m
    simp only [u,Spring.velocity,ht,mul_zero,zero_add,y,V,e,hp]
    ring
  have hz : (q 0,v 0) = z := hc.start z
  have hh := hg.actual hf mg h
  have hx₀ : p 0 = Q 0 := by simp [p,Spring.position,Q,x]
  have hv₀ : u 0 = V 0 := by simp [u,Spring.velocity,V,y]
  simp only [hx₀,hv₀,hx,hv,sub_self,zero_smul,add_zero,hz] at hh
  exact hh.symm

assert_kernel_only replace_force
assert_kernel_only replace_phase

end TetraStereo.Engine.RingSaddle.Passage
end
