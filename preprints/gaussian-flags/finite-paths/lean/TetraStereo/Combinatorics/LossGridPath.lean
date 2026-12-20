import TetraStereo.Combinatorics.FramePath
import Mathlib.Data.Finset.Max

/-! # Loss schedules give equal-cell paths, with exact loss times even at ties -/
namespace Graviterra.LossGrid
open CubeAdapt Fintype
open scoped Classical
noncomputable section
variable {A : Type} {N : ℕ} (e : A ≃ Word N) (x : Fin N → ℝ)

def cuts (a : ℝ) : Setoid A where
  r z w := ∀ i, a ≤ x i → e z i = e w i
  iseqv := ⟨fun _ _ _ => rfl,fun s i t => (s i t).symm,
    fun h f i t => (h i t).trans (f i t)⟩

lemma path : Path (cuts e x) :=
  Seed.coordinatePath (β := fun _ => Bool) e x (fun _ _ _ => Iff.rfl)

lemma sorted (s : Antitone x) (a : ℝ) : Adapted e (cuts e x a) := by
  let t := Finset.univ.filter fun i => x i < a
  by_cases r : t.Nonempty
  · let j := t.min' r
    have test (i : Fin N) : a ≤ x i ↔ i.val < j.val := by
      have z : x j < a := (Finset.mem_filter.mp (t.min'_mem r)).2
      exact ⟨fun h => show i < j from lt_of_not_ge fun q => z.not_ge (h.trans (s q)),
        fun h => le_of_not_gt fun q => (show i < j from h).not_ge
          (t.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩))⟩
    refine ⟨j.val,j.isLt.le,fun y z => ?_⟩
    change (∀ i, a ≤ x i → e y i = e z i) ↔ _
    simp_rw [test]
    rfl
  refine ⟨N,le_rfl,fun y z => ⟨fun b i _ => b i ?_,fun b i _ => b i i.isLt⟩⟩
  exact le_of_not_gt fun q => r ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q⟩⟩

lemma exact_times (s : Antitone x) : (times (cuts e x) : Fin N → ℝ) = x := by
  have p := (path e x).reads (sorted e x s)
  funext i
  suffices ∀ a, a ≤ times (cuts e x) i ↔ a ≤ x i by
    exact le_antisymm ((this _).mp le_rfl) ((this _).mpr le_rfl)
  intro a
  have z := p a (e.symm (fun _ => false)) (e.symm (fun j => decide (j = i)))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at z
  have neq (l : Fin N → ℝ) :
      (∀ j, a ≤ l j → (false : Bool) = decide (j = i)) ↔ ¬a ≤ l i := by
    constructor
    · intro h ha
      have k := h i ha
      simp at k
    intro h j hj
    simp [show j ≠ i from fun v => h (v ▸ hj)]
  change (∀ j, a ≤ x j → e _ j = e _ j) ↔ _ at z
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,neq] at z
  apply not_iff_not.mp
  rw [z]
  constructor
  · intro t
    funext j
    have ne : j.val ≠ i := by
      intro r
      exact t (r ▸ (Finset.mem_filter.mp j.property).2)
    simp [CubePaths.view,ne]
  intro r t
  have b := congrFun r ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩⟩
  simp [CubePaths.view] at b

#print axioms path
#print axioms exact_times
end
end Graviterra.LossGrid
