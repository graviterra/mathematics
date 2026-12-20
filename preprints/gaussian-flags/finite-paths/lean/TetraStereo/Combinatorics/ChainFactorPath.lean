import TetraStereo.Combinatorics.ChainFactorLoss

/-! # Exactly one nontrivial factor for each distinct loss

The threshold convention retains a symbol at its loss time. The list
of thresholds is strict, hence all simultaneous losses form one digit.
A singleton alphabet gives the empty product.
-/
namespace Graviterra.ChainFactor
open CubeAdapt
noncomputable section
variable {α : Type} {m : ℕ} {P : ℝ → Setoid α}

def lossSet (P : ℝ → Setoid α) := {t | ∃ x y, x ≠ y ∧ loss P x y = t}

theorem Tower.first_split (T : Tower α m) {x y : α} (ne : x ≠ y) :
    ∃ i : Fin m, (T.level i.castSucc).r x y ∧ ¬(T.level i.succ).r x y := by
  by_contra! step
  have all (j : Fin (m+1)) : (T.level j).r x y := by
    induction j using Fin.induction with
    | zero => rw [T.first];trivial
    | succ i ih => exact step i ih
  have last := all (Fin.last m)
  rw [T.last] at last
  exact ne last

theorem Tower.actual (T : Tower α m) (h : Set.range P ⊆ Set.range T.level) :
    Set.range (T.time P) = lossSet P := by
  ext t
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨x,y,a,b⟩ := T.separates i
    exact ⟨x,y,by rintro rfl;exact b ((T.level i.succ).refl _),(T.time_eq h i a b).symm⟩
  rintro ⟨x,y,ne,rfl⟩
  obtain ⟨i,a,b⟩ := T.first_split ne
  exact ⟨i,T.time_eq h i a b⟩

def Reads {D : Fin m → Type} (P : ℝ → Setoid α) (t : Fin m → ℝ)
    (e : α ≃ (∀ i, D i)) : Prop :=
  ∀ r x y, (P r).r x y ↔ ∀ i, r ≤ t i → e x i = e y i

theorem coordinates [Finite α] [Nonempty α] (p : Path P) :
    ∃ (m : ℕ) (d : Fin m → ℕ) (t : Fin m → ℝ) (e : α ≃ (∀ i, Fin (d i))),
      (∀ i, 1 < d i) ∧ StrictAnti t ∧ Set.range t = lossSet P ∧ Reads P t e := by
  obtain ⟨m,T,h⟩ := path_tower p
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨m,T.width a,T.time P,T.encode a,T.width_gt_one a,T.strict h.ge h.le p,
    T.actual h.ge,T.reads h.ge p a⟩

theorem Reads.prefixes {D : Fin m → Type} {t : Fin m → ℝ} (s : StrictAnti t)
    {e : α ≃ (∀ i, D i)} (r : Reads P t e) (i : Fin m) (x y : α) :
    (P (t i)).r x y ↔ Same i.succ (e x) (e y) := by
  rw [r]
  constructor
  · intro h j hj
    exact h j (s.antitone (show j ≤ i from Nat.le_of_lt_succ hj))
  intro h j hj
  exact h j (Nat.lt_succ_of_le (show j ≤ i from s.le_iff_ge.mp hj))

#print axioms Tower.actual
#print axioms coordinates
#print axioms Reads.prefixes
end
end Graviterra.ChainFactor
