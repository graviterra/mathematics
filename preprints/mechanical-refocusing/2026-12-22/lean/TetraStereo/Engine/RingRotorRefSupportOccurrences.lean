import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportExpansion

/-!
# A nonzero tensor entry needs two occurrences outside the impulse kernel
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

theorem to_front {i j : Fin (m+2)} (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (m+2)), σ 0 = i ∧ σ (Fin.succ 0) = j := by
  let s := Equiv.swap (0 : Fin (m+2)) i
  have h : (0 : Fin (m+2)) ≠ s.symm j := by
    rw [ne_eq,Equiv.eq_symm_apply]
    simpa [s] using hij
  refine ⟨(Equiv.swap (Fin.succ 0) (s.symm j)).trans s, ?_, ?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.succ_ne_zero _)) h]
    exact Equiv.swap_apply_left _ _
  rw [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.apply_symm_apply]

theorem Sym.tail {B : X [×(m+1)]→L[ℝ] ℝ} (v : Fin (m+1) → X) :
    B.curryLeft (v 0) (fun i => v i.succ) = B v := by
  rw [ContinuousMultilinearMap.curryLeft_apply]
  exact congrArg B (Fin.cons_self_tail v)

theorem Sym.restrict (p : Sym D) (W : Submodule ℝ X)
    (e : ∀ x ∈ W, D (fun _ => x) = 0) (v : Fin m → X) (hv : ∀ i, v i ∈ W) : D v = 0 := by
  let F := D.compContinuousLinearMap fun _ => W.subtypeL
  have q : Sym F := fun x σ => p (fun i => (x i : X)) σ
  exact q.vanish (fun x => e x x.property) (fun i => ⟨v i,hv i⟩)

theorem JetForm.many {d : X → X} (g : JetForm d m) (W : Submodule ℝ X) (e : ∀ x ∈ W, d x = 0)
    {v : Fin (m+2) → X} (ne : g.D v ≠ 0) (i : Fin (m+2)) :
    ∃ j, j ≠ i ∧ v j ∉ W := by
  by_contra! h
  let σ := Equiv.swap 0 i
  have n (k : Fin (m+1)) : σ k.succ ≠ i := by
    rw [show i = σ 0 from (Equiv.swap_apply_left _ _).symm]
    exact σ.injective.ne (Fin.succ_ne_zero _)
  apply ne
  rw [← g.sym v σ,← Sym.tail (v ∘ σ)]
  refine (g.sym.curry _).restrict W ?_ _ (fun k => h _ (n k))
  intro x hx
  simp [g.first,e x hx]

assert_kernel_only to_front
assert_kernel_only Sym.tail
assert_kernel_only Sym.restrict
assert_kernel_only JetForm.many

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
