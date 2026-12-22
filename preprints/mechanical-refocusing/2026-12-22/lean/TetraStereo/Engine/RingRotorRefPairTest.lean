import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefLinearAlias

/-!
# Isolating one nonlinear pair even when the harmonic background changes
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


/-- Test one pair by changing one endpoint and reading the force at
the other. No other edge sees both test configurations. -/
def PairTests (J : ι → X →L[ℝ] Y) : Prop :=
  ∀ i (z : Y), ∃ x y, J i x = z ∧ J i y = z ∧ ∀ j, j ≠ i → J j x = 0 ∨ J j y = 0

def tailForce (I : Finset ι) (e : ι → Bond X Y) (H : X →L[ℝ] X) (x : X) :=
  mixed I e H x - (H + detector I e) x

theorem tailForce_sum (I : Finset ι) (e : ι → Bond X Y) (H : X →L[ℝ] X) (x y : X) :
    ⟪tailForce I e H x,y⟫_ℝ =
      ∑ j ∈ I, ((e j).k*(e j).rest/(e j).r x)*⟪(e j).J x,(e j).J y⟫_ℝ := by
  simp only [tailForce,mixed,detector,Finset.sum_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,
    add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,Bond.force,add_sub_cancel_left,
    sum_inner,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]

def value (e : Bond X Y) (z : Y) :=
  e.k*e.rest/Real.sqrt (‖z‖^2 + e.a^2)*‖z‖^2

theorem pair_read [DecidableEq ι] (I : Finset ι) (e : ι → Bond X Y)
    (he : ∀ i, (e i).J = J i) (H : X →L[ℝ] X)
    (z : Y) (hx : J i x = z) (hy : J i y = z)
    (ho : ∀ j, j ≠ i → J j x = 0 ∨ J j y = 0) :
    ⟪tailForce I e H x,y⟫_ℝ = if i ∈ I then value (e i) z else 0 := by
  rw [tailForce_sum]
  have hv (j : ι) (hn : j ≠ i) :
      ((e j).k*(e j).rest/(e j).r x)*⟪(e j).J x,(e j).J y⟫_ℝ = 0 := by
    rw [he]
    rcases ho j hn with p|p <;> simp [p]
  split
  next h =>
    rw [Finset.sum_eq_single_of_mem i h (fun j _ hn => hv j hn),Bond.r,he,
      hx,hy,real_inner_self_eq_norm_sq,value]
  next h => exact Finset.sum_eq_zero fun j hj => hv j (fun p => h (p ▸ hj))

assert_kernel_only tailForce_sum
assert_kernel_only pair_read

end TetraStereo.Engine.RingSaddle.Passage
end
