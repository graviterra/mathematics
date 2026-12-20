import TetraStereo.Combinatorics.FramePath

/-! # Every uniform binary path comes from an admissible seed

The converse uses canonical loss times of the path. Ties, unused
coordinates and the loss at zero are allowed.
-/
namespace Graviterra.Seed
open SignedOrbit SignedSelection CubeAdapt CubePaths
noncomputable section

def ofLosses (s : Finset ℕ) (e : Equiv.Perm (Cube s)) (d : s → ℝ) : Code :=
  frame s (lift s e.symm) (fun i => if h : i ∈ s then decide (0 ≤ d ⟨i,h⟩) else false)
    (fun i => if h : i ∈ s then |d ⟨i,h⟩| else 0)

theorem losses_on (s : Finset ℕ) (e : Equiv.Perm (Cube s)) (d : s → ℝ) :
    On s (ofLosses s e d) := by
  unfold ofLosses
  exact frame_on (lift_within _) fun i hi => by rw [dif_pos hi]; exact abs_nonneg _

theorem cubePath_losses (s : Finset ℕ) (e : Equiv.Perm (Cube s)) (d : s → ℝ)
    (t : ℝ) (x y : Cube s) :
    (cubePath s (ofLosses s e d) t).r x y ↔ ∀ i : s, t ≤ d i → e x i = e y i := by
  unfold ofLosses
  rw [cubePath_frame]
  · apply forall_congr'
    intro i
    by_cases h : 0 ≤ d i
    · simp [loss,i.property,h,abs_of_nonneg h]
    simp [loss,i.property,h,abs_of_neg (lt_of_not_ge h)]
  intro i
  split
  · exact abs_nonneg _
  exact le_rfl

theorem path_iff_seed {s : Finset ℕ} (P : ℝ → Setoid (Cube s)) :
    Path P ↔ ∃ a, On s a ∧ cubePath s a = P := by
  constructor
  · intro hp
    let q := s.equivFin
    let u : Cube s ≃ Word s.card := Equiv.arrowCongr q (Equiv.refl Bool)
    obtain ⟨e,r,_⟩ := hp.coordinates ((Nat.card_congr u).trans (cardWord _))
    let d := times (n := s.card) P
    refine ⟨ofLosses s (e.trans u.symm) (d ∘ q),losses_on _ _ _,?_⟩
    funext t
    apply Setoid.ext
    intro x y
    rw [cubePath_losses,r t x y]
    change (∀ i : s, t ≤ d (q i) → e x (q i) = e y (q i)) ↔ _
    constructor
    · intro h
      funext i
      have hi := (Finset.mem_filter.mp i.property).2
      have g := h (q.symm i.val)
      rw [q.apply_symm_apply] at g
      exact g hi
    intro h i hi
    exact congrFun h ⟨q i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  rintro ⟨a,h,rfl⟩
  exact h.path

#print axioms losses_on
#print axioms cubePath_losses
#print axioms path_iff_seed
end
end Graviterra.Seed
