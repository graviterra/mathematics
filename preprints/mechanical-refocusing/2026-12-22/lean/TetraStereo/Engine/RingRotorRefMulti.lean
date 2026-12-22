import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSmoothMoment
import TetraStereo.Engine.RingRotorRefPositiveMoments
import TetraStereo.Engine.RingRotorRefGronwallMixed

/-! # Finite positive profiles on a common family of tested bonds -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y}

def field (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (H : X →L[ℝ] X) :=
  mixed (Finset.univ.sigma I) (fun p => e p.1 p.2) H

def near (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (H : X →L[ℝ] X) :=
  nearMatrix (Finset.univ.sigma I) (fun p => e p.1 p.2) H

def weight (b : Bond X Y) := b.k*b.rest/b.a^3

def Valid (J : ι → X →L[ℝ] Y) (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) : Prop :=
  ∀ i, ∀ u ∈ I i, (e i u).J = J i ∧ ((e i u).a^2)⁻¹ = u

def mom (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (i : ι) (j : ℕ) :=
  ScaleMoments.moment (I i) (fun u => weight (e i u)) j

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem weight_pos (b : Bond X Y) : 0 < weight b :=
  div_pos (mul_pos b.hk b.hr) (pow_pos b.ha _)

assert_kernel_only weight_pos
end TetraStereo.Engine.RingSaddle.Passage.Multi
end

