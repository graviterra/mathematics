import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityReports

/-! # Reduction of the unrestricted scalar reversing rival to a strictly increasing well -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Scalar

open Set Filter Real Endpoint Refocus
open scoped Topology InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {F G : X → X} {U V : X → ℝ} {d : X} {L M : Set ℝ} {k h : ℝ}
    {A T : X →L[ℝ] X}

/-- The complete scalar hypotheses needed by the turning-time argument,
with the actual projected force and normalized potential. -/
structure Reduction (G : X → X) (V : X → ℝ) (M : Set ℝ) (d : X) : Prop where
  work : Work (component G d) (potential V d)
  zero : potential V d 0 = 0
  even : ∀ x, potential V d (-x) = potential V d x
  mono : StrictMonoOn (potential V d) (Ici 0)
  nonzero : ∃ s ∈ M, s ≠ 0
  axis : ∀ s : ℝ, G (s • d) = component G d s • d
  project : ∀ x, ⟪d,G x⟫_ℝ = component G d ⟪d,x⟫_ℝ
  modulus : ∀ s ∈ M, ∀ q v, Motion (component G d) q v → |q (|s|)| = |q 0|

theorem lift (axis : ∀ s : ℝ, G (s • d) = component G d s • d) {q v : ℝ → ℝ}
    (m : Motion (component G d) q v) :
    Motion G (fun t => q t • d) (fun t => v t • d) := by
  constructor
  · exact fun t => (m.position t).smul_const d
  · intro t
    rw [axis]
    exact (m.velocity t).smul_const d

theorem prepare [FiniteDimensional ℝ X] (r : Split F U A T) (h₀ : F 0 = 0)
    (u : Resonance A T L d k) (hf : changesSign L k)
    (line : resonantSpace A T L ≤ Submodule.span ℝ {d})
    (hv : Work G V) (he : observation F L = observation G M) :
    Reduction G V M d := by
  obtain ⟨axis,project⟩ := separates r h₀ u hf line hv he
  have flip := reverse_ticket r h₀ u hf he
  have eq : observation G (abs '' M) = observation G M := by
    rw [observation,travel_abs_image,observation]
  have read := constrained (r.axis _ _ u) u.times (he.trans eq.symm)
  have work := component_work hv d
  obtain ⟨s,hs,hn⟩ := nonzero_schedule u.unit flip
  have mo := Cycles.coercive u.unit project work (abs_pos.mpr hn) (mem_image_of_mem abs hs)
    read (fun a _ => by rw [eq]; exact flip a)
  refine ⟨work,by simp [potential],even_reversal hv flip,mo.1,⟨s,hs,hn⟩,axis,project,?_⟩
  intro t ht q v m
  have e : (q 0 • d,q |t| • d,kinetic (v 0 • d)+1) ∈ observation G (abs '' M) :=
    subset_closure ⟨_,⟨_,_,|t|,lift axis m,mem_image_of_mem abs ht,rfl,rfl,rfl⟩,by simp⟩
  simpa only [real_inner_smul_right,u.unit,mul_one] using read _ _ _ e

assert_kernel_only Reduction
assert_kernel_only lift
assert_kernel_only prepare
end TetraStereo.Engine.RingSaddle.Passage.Scalar
end
