import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStress

/-! # Global and local observations under a scalar stress test -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Filter Set Refocus
open scoped Topology InnerProductSpace

variable {X Y ι V Q : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
  {W : Submodule ℝ X} {g f : ι → Y → Y} {x : X}


namespace Incidence
variable {U Z : X → ℝ} {L M : Set ℝ} {A T : X →L[ℝ] X} {h : ℝ}
  (G : Incidence V J) (r : Split (assembled J f) U A T) (hv : Work (assembled J g) Z)

include r hv

theorem centered (P : Rows Q J (quiet A T (closure L))) (free : G.Free P)
    (he : observation (assembled J f) L = observation (assembled J g) M)
    (i : ι) (z : Y) : f i z - g i z = f i 0 - g i 0 :=
  G.rigid P free (r.hidden hv he) i z

variable [Fintype V] (ha : AnalyticOnNhd ℝ (assembled J f) univ)
  (hl : h ∈ closure L) (hh : 0 < h)
include ha hl hh

theorem patch (P : Rows Q J (quiet A T {h})) (free : G.Free P)
    {D : Set X} {p : X} {B : ℝ}
    (hx : D ∈ 𝓝 x) (hy : D ∈ 𝓝 (r.complete.atTime h (x,p)).1)
    (hp : kinetic p < B) (hq : kinetic (r.complete.atTime h (x,p)).2 < B)
    (he : LocalView (assembled J f) (assembled J g) L M D B) :
    ∀ᶠ z in 𝓝 (0:Y), ∀ i, inc J f g x i z = 0 :=
  G.local_rigid P free (r.hidden_of_admitted ha hv hl hh hx hy hp hq he)

theorem germ (P : Rows Q J (quiet A T {h})) (free : G.Free P)
    (hx : assembled J f x = 0) (he : SameGerm (assembled J f) (assembled J g) L M x) :
    ∀ᶠ z in 𝓝 (0:Y), ∀ i, inc J f g x i z = 0 :=
  G.local_rigid P free (r.local_hidden ha hv hx hl hh he)

assert_kernel_only centered
assert_kernel_only patch
assert_kernel_only germ
end Incidence
end TetraStereo.Engine.RingSaddle.Passage
end
