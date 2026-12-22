import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefPairTest
import TetraStereo.Engine.RingRotorRefParameters

/-!
# Recovering the amplitude and softening of a positive-rest interaction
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

variable {ι Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] {J : ι → X →L[ℝ] Y}
    {e f' : ι → Bond X Y} {I I' : Finset ι} {i : ι}
    {P : X →L[ℝ] X}


namespace PairTests
variable {p q : Bond X Y}

def proxy (p : Bond X Y) : Stretch :=
  ⟨1,p.k*p.rest,p.a,one_pos,(mul_pos p.hk p.hr).le,p.ha⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem value_positive (p : Bond X Y) (z : Y) (hz : z ≠ 0) : 0 < value p z := by
  have hp := p.hk
  have hr := p.hr
  have ha := p.ha
  unfold value
  positivity

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem amplitude [Nontrivial Y] (h : ∀ z : Y, value p z = value q z) :
    p.a = q.a ∧ p.k*p.rest = q.k*q.rest := by
  have hp : ((proxy p).pull : Y → Y) = (proxy q).pull := by
    funext z
    by_cases hz : z = 0
    · rw [hz,Stretch.pull_zero,Stretch.pull_zero]
    · have eq := mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)) (h z)
      simp only [proxy,Stretch.pull,Stretch.radius,one_mul,eq]
  exact ⟨Stretch.softening_eq hp (mul_pos p.hk p.hr),Stretch.rest_eq hp⟩

end PairTests

assert_kernel_only PairTests.value_positive
assert_kernel_only PairTests.amplitude

end TetraStereo.Engine.RingSaddle.Passage
end
