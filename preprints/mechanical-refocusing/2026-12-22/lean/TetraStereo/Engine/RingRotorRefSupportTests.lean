import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefSupportTransfer
import TetraStereo.Engine.RingRotorRefSupportOccurrences
import TetraStereo.Engine.RingRotorRefCyclesProduct

/-!
# Every surviving tensor entry passes the modal tests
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
    [FiniteDimensional ℝ X] {m : ℕ} {D : X [×m]→L[ℝ] ℝ}

theorem JetForm.tests {d : X → X} (g : JetForm d m)
    {B : ℝ → X →L[ℝ] X} (cont : ∀ x, Continuous (fun t => B t x))
    {S : X →L[ℝ] X} (ker : ∀ x, S x = 0 → d x = 0)
    {v : Fin (m+2) → X} {w : Fin (m+2) → ℝ} (a : ∀ i, Clock.Wave (w i)) {h : ℝ}
    (modes : ∀ i, (∀ t, B t (v i) = (a i).C t • v i) ∧ S (v i) = (a i).S h • v i)
    (test : ∀ i j, ∀ c : ℝ → ℝ, c = (a j).C ∨ c = (a j).S → ∀ x,
      (∫ t in (0:ℝ)..h, (a i).S (h-t) * c t *
        ⟪v i,fderiv ℝ d (B t x) (v j)⟫_ℝ) = 0)
    (ne : g.D v ≠ 0) : Tests a h := by
  have many (i : Fin (m+2)) : ∃ j, j ≠ i ∧ (a j).S h ≠ 0 := by
    obtain ⟨j,ji,nj⟩ := g.many (LinearMap.ker S.toLinearMap) ker ne i
    exact ⟨j,ji,fun z => nj (show S (v j) = 0 from by rw [(modes j).2,z,zero_smul])⟩
  have pair (i j : Fin (m+2)) (ij : i ≠ j) :
      (a i).C h * integralMode w a h {i} = (a i).S h * integralMode w a h ∅ ∧
      (a i).C h * integralMode w a h {i,j} = (a i).S h * integralMode w a h {j} := by
    obtain ⟨σ,hi,hj⟩ := to_front ij
    apply raw_product a h i j σ hi hj
    intro c hc
    have cc : Continuous c := hc.elim (fun e => e.symm ▸ (a j).cc) (fun e => e.symm ▸ (a j).cs)
    have nz : (g.D.curryLeft (v i)).curryLeft (v j)
        (fun k : Fin m => v (σ k.succ.succ)) ≠ 0 := by
      have p : g.D (v ∘ σ) ≠ 0 := by rw [g.sym]; exact ne
      rw [← Sym.tail (v ∘ σ),
        ← Sym.tail (fun k : Fin (m+1) => (v ∘ σ) k.succ)] at p
      simpa only [Function.comp_apply,hi,hj] using p
    exact g.raw_zero cont (((a i).cs.comp (continuous_const.sub continuous_id')).mul cc)
      (test i j c hc) nz (fun k => (a (σ k.succ.succ)).C) (fun k => (modes _).1)
  refine ⟨many,fun i => ?_,fun i j ij => (pair i j ij).2⟩
  obtain ⟨j,ji,_⟩ := many i
  exact (pair i j ji.symm).1

assert_kernel_only JetForm.tests

end Extended
end Reversal

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
