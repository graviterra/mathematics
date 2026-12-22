import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTriPhase
import TetraStereo.Engine.RingRotorRefClockProjection

/-! # Changing one harmonic coordinate while preserving every launch from rest -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

open Real Census

variable {F G : X → X} {d : X} {k j : ℝ}

omit [FiniteDimensional ℝ X] in
theorem scalar (r : Axis F d k) {q v : ℝ → X} (m : Motion F q v) (h : ℝ) :
    ⟪d,q h⟫_ℝ = Spring.position k ⟪d,q 0⟫_ℝ ⟪d,v 0⟫_ℝ h := by
  have mm : Motion (Spring.force k) (fun s => ⟪d,q s⟫_ℝ)
      (fun s => ⟪d,v s⟫_ℝ) := project_motion m r.project
  exact (mm.unique (Spring.smooth k)
    (Spring.motion r.positive.ne' ⟪d,q 0⟫_ℝ ⟪d,v 0⟫_ℝ)
    (by simp [Spring.position]) (by simp [Spring.velocity]) h).1

omit [FiniteDimensional ℝ X] in
theorem replace_rest (r : Axis F d k) (a : Axis G d j) (hc : Complete F) (hg : Complete G)
    (hf : ContDiff ℝ 1 G) (he : ∀ x, G x = F x + ((k^2-j^2)*⟪d,x⟫_ℝ) • d)
    (hp : cos (k*h) = cos (j*h)) (s : X) :
    (hc.atTime h (s,0)).1 = (hg.atTime h (s,0)).1 := by
  let q := fun t => (hc.flow (s,0) t).1
  let v := fun t => (hc.flow (s,0) t).2
  have m : Motion F q v := hc.run (s,0)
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
    have h0 : v 0 = 0 := by simp [v,Complete.start]
    simp [Q,scalar r m h,p,x,y,Spring.position,h0,hp]
  have hz : (q 0,v 0) = (s,(0:X)) := hc.start _
  have hh := congrArg Prod.fst (hg.actual hf mg h)
  have hx₀ : p 0 = Q 0 := by simp [p,Spring.position,Q,x]
  have hv₀ : u 0 = V 0 := by simp [u,Spring.velocity,V,y]
  simp only [hx₀,hv₀,hx,sub_self,zero_smul,add_zero,hz] at hh
  exact hh.symm

assert_kernel_only scalar
assert_kernel_only replace_rest
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
