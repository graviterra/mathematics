import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAverageRigid

/-! # From intrinsic eigenspace reflections to modal sign invariance -/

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
open Fourier
variable {G B : X → X} {V : X → ℝ}
variable [Fintype κ] {w : κ → ℝ}
variable [DecidableEq κ] {Z : X → κ → X}

/-- Reflect the full eigenspace for one eigenvalue. The complementary
vector has no component in that eigenspace. -/
def Reflections (A : X →L[ℝ] X) (V : X → ℝ) : Prop :=
  ∀ (r : ℝ) (u v : X), A u = r • u →
    (∀ y, A y = r • y → ⟪v,y⟫_ℝ = 0) → V (v-u) = V (v+u)

omit [FiniteDimensional ℝ X] in
theorem reflected_mix (sym : A.toLinearMap.IsSymmetric) (ref : Reflections A V)
    (mode : ∀ x i, A (Z x i) = w i • Z x i) (hw : Function.Injective w)
    (x : X) (i : κ) (a : κ → ℝ) :
    V (mix (Z x) (fun j => sign i j * a j)) = V (mix (Z x) a) := by
  let v := ∑ j ∈ Finset.univ.erase i, a j • Z x j
  have h (y : X) (hy : A y = w i • y) : ⟪v,y⟫_ℝ = 0 := by
    unfold v
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j hj => ?_
    have he : ⟪A (Z x j),y⟫_ℝ = ⟪Z x j,A y⟫_ℝ := sym _ _
    rw [mode,hy,real_inner_smul_left,real_inner_smul_right] at he
    have hn := sub_ne_zero.mpr (hw.ne (Finset.mem_erase.mp hj).1)
    have hz := (mul_eq_zero.mp (show (w j - w i) * ⟪Z x j,y⟫_ℝ = 0 by
      rw [sub_mul,he,sub_self])).resolve_left hn
    rw [real_inner_smul_left,hz,mul_zero]
  have r : mix (Z x) a = v + a i • Z x i :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have l : mix (Z x) (fun j => sign i j * a j) = v - a i • Z x i := by
    unfold mix
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),sub_eq_add_neg]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [sign,(Finset.mem_erase.mp hj).1]
    simp [sign]
  rw [l,r]
  exact ref _ _ _ (by rw [map_smul,mode,smul_comm]) h

theorem spectral_blocks (sym : A.toLinearMap.IsSymmetric) (ref : Reflections A V) :
    ∃ (ι : Type) (fi : Fintype ι) (di : DecidableEq ι) (w : ι → ℝ) (Z : X → ι → X),
      @Blocks X _ _ ι fi di A V w Z := by
  classical
  let n := Module.finrank ℝ X
  let e : Fin n → ℝ := sym.eigenvalues rfl
  let B := sym.eigenvectorBasis (show Module.finrank ℝ X = n from rfl)
  have he (j : Fin n) : A (B j) = e j • B j := sym.apply_eigenvectorBasis rfl j
  let I := Set.range e
  let tag : Fin n → I := fun j => ⟨e j,j,rfl⟩
  let z := fun (x : X) (i : I) =>
    ∑ j : Fin n, if i = tag j then ⟪B j,x⟫_ℝ • B j else 0
  have mode (x : X) (i : I) : A (z x i) = i.val • z x i := by
    unfold z
    rw [map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases eq : i = tag j
    · subst i
      simp only [if_true,map_smul,he]
      exact smul_comm _ _ _
    simp [eq]
  refine ⟨I,inferInstance,inferInstance,Subtype.val,z,?_,mode,
    reflected_mix sym ref mode Subtype.val_injective⟩
  intro x
  unfold z
  rw [Finset.sum_comm]
  simpa using B.sum_repr' x

assert_kernel_only reflected_mix
assert_kernel_only spectral_blocks
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
