import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAveragePotential

/-! # A Taylor tensor version of anisotropic rigidity -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

namespace Average
open MvPolynomial Radial
variable {κ : Type} {p : MvPolynomial κ ℝ} {C : κ → ℝ → ℝ}
variable {F : X → X} {A : X →L[ℝ] X} {D : ℝ → X → X} {m : ℕ}
    {y v q b : ℝ → X} {x : X} {hc : Complete F}
variable [Fintype κ] {w : κ → ℝ} {z : κ → X} {S : κ → ℝ → ℝ}

omit [FiniteDimensional ℝ X] in
theorem tensor_eval (T : MultilinearMap ℝ (fun _ : Fin m => X) ℝ) (z : κ → X) :
    ∃ p : MvPolynomial κ ℝ, ∀ a, eval a p = T (fun _ => mix z a) := by
  refine ⟨∑ r : Fin m → κ, (∏ i, MvPolynomial.X (r i)) *
    MvPolynomial.C (T (fun i => z (r i))),?_⟩
  intro a
  simp only [map_sum,map_mul,map_prod,eval_X,eval_C]
  have e := T.map_sum (fun _ (i : κ) => a i • z i)
  refine Eq.trans ?_ e.symm
  refine Finset.sum_congr rfl fun r _ => ?_
  exact (T.map_smul_univ (fun i => a (r i)) (fun i => z (r i))).symm

variable [DecidableEq κ]

theorem tensor_zero (hc : Complete F) (af : AnalyticOnNhd ℝ F univ)
    (f₀ : F 0 = 0) (ha : fderiv ℝ F 0 = A) (sym : A.toLinearMap.IsSymmetric)
    (hd : Continuous (Function.uncurry D))
    (he : ∀ s x, F (s • x) - A (s • x) = s^m • D s x)
    (hh : 0 < h) (rest : ∀ x, (hc.flow (x,0) h).2 = 0)
    (T : MultilinearMap ℝ (fun _ : Fin (m+1) => X) ℝ)
    (hw : Work (D 0) (fun x => T (fun _ => x)))
    (blocks : X → κ → X) (sum : ∀ x, ∑ i, blocks x i = x)
    (mode : ∀ x i, A (blocks x i) = w i • blocks x i)
    (flip : ∀ x i a, T (fun _ => mix (blocks x) (fun j => sign i j * a j)) =
      T (fun _ => mix (blocks x) a)) :
    (∀ x, T (fun _ => x) = 0) ∧ D 0 = 0 := by
  have hom (s : ℝ) (x : X) : T (fun _ => s • x) = s^(m+1) * T (fun _ => x) := by
    simpa using T.map_smul_univ (fun _ => s) (fun _ => x)
  obtain ⟨hv,hu⟩ := potential_zero hc af f₀ ha sym hd he hh rest hw hom
    blocks sum mode (fun x => tensor_eval T (blocks x)) flip
  exact ⟨fun x => congrFun hv x,hu⟩

assert_kernel_only tensor_eval
assert_kernel_only tensor_zero
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
