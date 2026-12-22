import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStressCuts

/-! # Dimension of the physical stress space via the untouched chords -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Refocus Module
open scoped InnerProductSpace

variable {X Y ι V Q : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y} {W : Submodule ℝ X}

/-- The image of the full mass-normalized Laplacian lies in W. -/
def laplaceStress (J : ι → X →L[ℝ] Y) (W : Submodule ℝ X) : Submodule ℝ (ι → ℝ) where
  carrier := {c | ∀ x : X, (∑ i, c i • (J i).adjoint (J i x)) ∈ W}
  zero_mem' := by intro x; simp
  add_mem' := by
    intro c e hc he x
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    exact W.add_mem (hc x) (he x)
  smul_mem' := by
    intro a c hc x
    simpa only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] using W.smul_mem a (hc x)

namespace Incidence

def stressSpace (G : Incidence V J) (P : Rows Q J W) : Submodule ℝ (ι → ℝ) where
  carrier := {c | G.Stress P c}
  zero_mem' := by intro v q; simp
  add_mem' := by
    intro c e hc he v q
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hc v q,he v q,add_zero]
  smul_mem' := by
    intro a c hc v q
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,← Finset.mul_sum,hc v q,mul_zero]

/-- A row family need only kill W. It need not detect the whole complement. -/
theorem laplace_le [Nontrivial Y] (G : Incidence V J) (P : Rows Q J W) :
    laplaceStress J W ≤ G.stressSpace P := by
  obtain ⟨z,hz⟩ := exists_ne (0:Y)
  intro c hc v q
  have e := P.kill q _ (hc (G.move v z))
  simp only [G.shift,map_sum,map_smul,P.edge,smul_smul] at e
  rw [← Finset.sum_smul] at e
  have eq := (smul_eq_zero.mp e).resolve_right hz
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) eq
  ring

variable {G : Incidence V J} {P : Rows Q J W} {active : Set ι} (B : G.Stars P active)

def Stars.Cuts (C : Finset ι) : Prop :=
  ∀ i, B.untouched i → i ∉ C → ∃ S : Finset V, (∑ v ∈ S, G.s v i) ≠ 0 ∧
    ∀ j, B.untouched j → j ∉ C → j ≠ i → (∑ v ∈ S, G.s v j) = 0

theorem Stars.rank_chords (C : Finset ι) (cuts : B.Cuts C) :
    finrank ℝ (G.stressSpace P) ≤ C.card := by
  let read : G.stressSpace P →ₗ[ℝ] (C → ℝ) :=
    { toFun := fun c i => c.val i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have h : Function.Injective read := by
    intro c e eq
    exact Subtype.ext (B.chords (C : Set ι) cuts c.property e.property
      (fun i hi => congrFun eq ⟨i,hi⟩))
  simpa only [finrank_fintype_fun_eq_card,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective h

theorem Stars.laplace_rank [Nontrivial Y] (C : Finset ι) (cuts : B.Cuts C) :
    finrank ℝ (laplaceStress J W) ≤ C.card :=
  (Submodule.finrank_mono (G.laplace_le P)).trans (B.rank_chords C cuts)

assert_kernel_only laplaceStress
assert_kernel_only stressSpace
assert_kernel_only laplace_le
assert_kernel_only Stars.rank_chords
assert_kernel_only Stars.laplace_rank

end Incidence

end TetraStereo.Engine.RingSaddle.Passage
end
