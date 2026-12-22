import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportMode
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Polarization of real symmetric forms
-/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

namespace Reversal
namespace Extended

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {D : X [×m]→L[ℝ] ℝ}

def Sym (D : X [×m]→L[ℝ] ℝ) : Prop :=
  ∀ (v : Fin m → X) (σ : Equiv.Perm (Fin m)), D (v ∘ σ) = D v

theorem Sym.vanish (p : Sym D) (h : ∀ x, D (fun _ => x) = 0) (v : Fin m → X) :
    D v = 0 := by
  have e := D.iteratedFDeriv_comp_diagonal 0 v
  have z : (fun x => D (fun _ => x)) = (fun _ => (0 : ℝ)) := funext h
  have w (σ : Equiv.Perm (Fin m)) : D (fun i => v (σ i)) = D v := p v σ
  simp only [z,iteratedFDeriv_zero_fun,Pi.zero_apply,ContinuousMultilinearMap.zero_apply,w,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by positivity)

theorem Sym.curry {B : X [×(m+1)]→L[ℝ] ℝ} (p : Sym B) (z : X) :
    Sym (B.curryLeft z) := by
  intro v σ
  let i : Fin m ↪ Fin (m+1) := ⟨Fin.succ, Fin.succ_injective _⟩
  have e : (Fin.cons (α := fun _ => X) z (v ∘ σ)) =
      Fin.cons (α := fun _ => X) z v ∘ σ.viaEmbedding i := by
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Function.comp_apply, Equiv.Perm.viaEmbedding_apply_of_notMem]
      · simp
      rintro ⟨k,h⟩
      exact Fin.succ_ne_zero k h
    change Fin.cons (α := fun _ => X) z (v ∘ σ) k.succ =
      Fin.cons (α := fun _ => X) z v (σ.viaEmbedding i (i k))
    rw [Equiv.Perm.viaEmbedding_apply]
    simp [i]
  rw [ContinuousMultilinearMap.curryLeft_apply,
    ContinuousMultilinearMap.curryLeft_apply,e]
  exact p _ _

theorem Sym.variation {B : X [×(m+1)]→L[ℝ] ℝ} (p : Sym B) (x z : X) :
    HasDerivAt (fun t : ℝ => B (fun _ => x + t • z))
      ((m+1 : ℝ) * B.curryLeft z (fun _ => x)) 0 := by
  have a : HasDerivAt (fun t : ℝ => fun _ : Fin (m+1) => x + t • z)
      (fun _ => z) 0 := hasDerivAt_pi.mpr fun _ =>
    by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const z).const_add x
  have b := (B.hasFDerivAt _).comp_hasDerivAt 0 a
  simp only [zero_smul,add_zero,ContinuousMultilinearMap.linearDeriv_apply] at b
  have q (j : Fin (m+1)) :
      B (Function.update (fun _ => x) j z) = B.curryLeft z (fun _ => x) := by
    rw [ContinuousMultilinearMap.curryLeft_apply,
      ← p (Function.update (fun _ => x) j z) (Equiv.swap 0 j)]
    congr 1
    funext i
    rw [Function.comp_apply,Function.update_apply]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    simp [Equiv.swap_apply_eq_iff]
  simpa only [q, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one,Function.comp_def] using b

theorem diagonal {u : X → ℝ} (hu : ContDiff ℝ ω u) (h : ∀ (s : ℝ) x, u (s • x) = s^m * u x)
    (x : X) : iteratedFDeriv ℝ m u 0 (fun _ => x) = (m.factorial : ℝ) * u x := by
  let g : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight x
  have e : (u ∘ g) = fun t => (u x) * t^m := funext fun t => by
    change u (t • x) = _
    rw [h,mul_comm]
  have y : iteratedDeriv m (u ∘ g) 0 = (m.factorial : ℝ) * u x := by
    rw [e,iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero,if_pos rfl,mul_comm]
  rw [iteratedDeriv_eq_iteratedFDeriv,
    g.iteratedFDeriv_comp_right hu 0 (by simp),map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply] at y
  simpa [g] using y

assert_kernel_only Sym
assert_kernel_only Sym.vanish
assert_kernel_only Sym.curry
assert_kernel_only Sym.variation
assert_kernel_only diagonal

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
