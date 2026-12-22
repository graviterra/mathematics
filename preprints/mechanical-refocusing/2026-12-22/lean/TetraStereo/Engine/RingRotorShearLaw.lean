import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusNewton
import TetraStereo.Engine.RingRotorCensusSymplectic

/-!
# The first integral visible to a sampled flow generates an exact momentum translation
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


/-- An invariant depending only on position has a very special
Hamiltonian vector field. The map must carry it to itself. -/
theorem vertical [FiniteDimensional ℝ X] (hp : Symplectic P) (ha : Work A U) (he : ∀ z, U (P z).1 = U z.1)
    (z : X × X) :
    fderiv ℝ P z (0,A z.1) = (0,A (P z).1) := by
  have p := (ha (P z).1).comp z (hp.diff z).hasFDerivAt.fst
  have q := (ha z.1).comp z hasFDerivAt_fst
  have e : (U ∘ (fun w => (P w).1)) = U ∘ Prod.fst := funext he
  have k (w : X × X) : ⟪-A (P z).1,(fderiv ℝ P z w).1⟫_ℝ = ⟪-A z.1,w.1⟫_ℝ :=
    DFunLike.congr_fun ((p.congr_of_eventuallyEq (EventuallyEq.of_eq e.symm)).unique q) w
  have iso (w : X × X) :
      omega (fderiv ℝ P z (0,A z.1)) (fderiv ℝ P z w) =
        omega (0,A (P z).1) (fderiv ℝ P z w) := by
    rw [hp.form]
    simpa [omega,real_inner_comm (A (P z).1),real_inner_comm (A z.1)] using (k w).symm
  have hi : Function.Injective (fderiv ℝ P z) := by
    intro u v huv
    have w (r : X × X) : omega u r = omega v r := by
      rw [← hp.form z,huv,hp.form]
    exact Prod.ext
      (ext_inner_right ℝ fun a => by simpa [omega] using w (0,a))
      (ext_inner_left ℝ fun a => by simpa [omega] using w (a,0))
  have ho : Function.Surjective (fderiv ℝ P z) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ P z).toLinearMap)).mp hi
  have f (w : X × X) :
      omega (fderiv ℝ P z (0,A z.1)) w = omega (0,A (P z).1) w := by
    obtain ⟨u,rfl⟩ := ho w
    exact iso u
  exact Prod.ext
    (ext_inner_right ℝ fun a => by simpa [omega] using f (0,a))
    (ext_inner_left ℝ fun a => by simpa [omega] using f (a,0))

assert_kernel_only vertical

end TetraStereo.Engine.RingSaddle.Passage
end
