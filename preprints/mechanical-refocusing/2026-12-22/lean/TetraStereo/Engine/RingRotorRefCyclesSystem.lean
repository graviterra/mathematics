import TetraStereo.KernelOnly
import Mathlib.Data.Fin.Tuple.Sort
import TetraStereo.Engine.RingRotorRefCyclesRecurrence

/-! # Relabeling the Boolean lattice of nonzero mode integrals -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended


variable {n : ℕ}

structure ModeSystem (z : Fin n → ℝ) (u : Finset (Fin n) → ℝ) : Prop where
  hz : ∀ i, 0 < z i ∧ z i < 1
  hsum : 1 < ∑ i, z i
  low : ∀ I, I.card ≤ 2 → u I = 0
  row : ∀ I : Finset (Fin n), I.Nonempty →
    (∑ i ∈ I, (1-z i) * u (I.erase i)) - (∑ i ∈ Iᶜ, z i * u (insert i I)) = 1 - (I.card : ℝ)

variable {z : Fin n → ℝ} {u : Finset (Fin n) → ℝ}

theorem ModeSystem.move (m : ModeSystem z u) (e : Equiv.Perm (Fin n)) :
    ModeSystem (z ∘ e) (fun I => u (I.map e.toEmbedding)) := by
  refine ⟨fun i => m.hz _,by rw [show ∑ i, (z ∘ e) i = ∑ i, z i from Equiv.sum_comp e z]; exact m.hsum,
    fun I h => m.low _ (by simpa using h),?_⟩
  intro I h
  have co : (I.map e.toEmbedding)ᶜ = Iᶜ.map e.toEmbedding := by
    ext j
    obtain ⟨i,rfl⟩ := e.surjective j
    change e.toEmbedding i ∈ _ ↔ e.toEmbedding i ∈ _
    simp
  have he := m.row (I.map e.toEmbedding) h.map
  rw [co,Finset.sum_map,Finset.sum_map,Finset.card_map] at he
  simpa only [Function.comp_apply,Finset.map_insert,Finset.map_erase,Equiv.coe_toEmbedding] using he

assert_kernel_only ModeSystem.move
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal.Reversal.Extended
end
