import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorShearExact

/-!
# Reversal removes the additive drift of a transported momentum translation
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {S T : Spectrum X} {U V : X → ℝ} {F G : X → X} {x y : X} {L M : Set ℝ}
  {q v : ℝ → X}


open MeasureTheory

open Metric
open scoped NNReal
variable {D J : Set X} {B C E : ℝ}

variable {P : X × X → X × X} {A : X → X} {h : ℝ}

open Endpoint


theorem Carries.vertical (h : Carries P A) (hp : Differentiable ℝ P) (z : X × X) :
    fderiv ℝ P z (0,A z.1) = (0,A (P z).1) := by
  let u := fun t : ℝ => (z.1,z.2 + t • A z.1)
  have du : HasDerivAt u (0,A z.1) 0 := by
    simpa [u] using (hasDerivAt_const (0:ℝ) z.1).prodMk
      (((hasDerivAt_id' 0).smul_const (A z.1)).const_add z.2)
  have dp := (hp z).hasFDerivAt.comp_hasDerivAt_of_eq 0 du (by simp [u])
  have e : P ∘ u = fun t : ℝ => ((P z).1,(P z).2 + t • A (P z).1) := funext (h z)
  rw [e] at dp
  apply dp.unique
  simpa using (hasDerivAt_const (0:ℝ) (P z).1).prodMk
    (((hasDerivAt_id' 0).smul_const (A (P z).1)).const_add (P z).2)

theorem Carries.invariant (h : Carries P A) (hp : Symplectic P)
    (hr : Endpoint.Reversible P) (ha : Work A U) (z : X × X) : U (P z).1 = U z.1 := by
  let d := fun u => U (P u).1 - U u.1
  have flat (u : X × X) : HasFDerivAt d (0 : X × X →L[ℝ] ℝ) u := by
    have p := (ha (P u).1).comp u (hp.diff u).hasFDerivAt.fst
    have q := (ha u.1).comp u hasFDerivAt_fst
    convert p.sub q using 1
    apply ContinuousLinearMap.ext
    intro w
    have k := hp.form u (0,A u.1) w
    rw [h.vertical hp.diff] at k
    change 0 = ⟪-A (P u).1,(fderiv ℝ P u w).1⟫_ℝ - ⟪-A u.1,w.1⟫_ℝ
    apply (sub_eq_zero.mpr _).symm
    simpa [omega,real_inner_comm (A (P u).1),real_inner_comm (A u.1)] using k
  have k := is_const_of_fderiv_eq_zero (fun r => (flat r).differentiableAt)
    (fun r => (flat r).fderiv) z (rev (P z))
  unfold d at k
  rw [hr z] at k
  simp only [rev] at k
  linarith only [k]

theorem carries_iff [FiniteDimensional ℝ X] (hp : Symplectic P)
    (hr : Endpoint.Reversible P) (ha : Work A U) :
    Carries P A ↔ ∀ z, U (P z).1 = U z.1 :=
  ⟨fun h => h.invariant hp hr ha,fun he => across hp.diff (vertical hp ha he)⟩

assert_kernel_only Carries.vertical
assert_kernel_only Carries.invariant
assert_kernel_only carries_iff

end TetraStereo.Engine.RingSaddle.Passage
end
