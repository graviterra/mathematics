import TetraStereo.Combinatorics.ChainFactorUnique
import TetraStereo.Combinatorics.FramePath

/-! # Intrinsic recovery of a chain and its pair losses

Any real-valued timing of a full finite product defines a path. If
the timing is antitone, each pair is lost exactly at the time of its
first differing digit, including when several consecutive times agree.
-/
namespace Graviterra.ChainFactor
open CubeAdapt
noncomputable section
variable {α : Type} {m : ℕ} {D : Fin m → Type} {P Q : ℝ → Setoid α}
    {e : α ≃ (∀ i, D i)} {t : Fin m → ℝ}

def model (e : α ≃ (∀ i, D i)) (t : Fin m → ℝ) (r : ℝ) : Setoid α :=
  Setoid.ker fun x (i : {j // r ≤ t j}) => e x i.val

theorem model_reads (e : α ≃ (∀ i, D i)) (t : Fin m → ℝ) : Reads (model e t) t e := by
  intro r x y
  rw [model, Setoid.ker_def]
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext (fun i => h _ i.property)⟩

theorem Reads.path (h : Reads P t e) : Path P := Seed.coordinatePath e t h

theorem path_iff [Finite α] [Nonempty α] :
    Path P ↔ ∃ (m : ℕ) (d : Fin m → ℕ) (t : Fin m → ℝ) (e : α ≃ (∀ i, Fin (d i))),
      (∀ i, 1 < d i) ∧ StrictAnti t ∧ Set.range t = lossSet P ∧ Reads P t e :=
  ⟨coordinates,fun ⟨_,_,_,_,_,_,_,h⟩ => h.path⟩

theorem first_diff {x y : α} (ne : x ≠ y) (e : α ≃ (∀ i, D i)) :
    ∃ i : Fin m, Same i.castSucc (e x) (e y) ∧ e x i ≠ e y i := by
  by_contra! step
  have all (j : Fin (m+1)) : Same j (e x) (e y) := by
    induction j using Fin.induction with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ i ih => exact (same_step i _ _).mpr ⟨ih,step i ih⟩
  exact ne (e.injective ((same_last _ _).mp (all _)))

theorem Reads.first_time (h : Reads P t e) (s : Antitone t) {x y : α} (i : Fin m)
    (prior : Same i.castSucc (e x) (e y)) (diff : e x i ≠ e y i) :
    loss P x y = t i := by
  have ne : x ≠ y := by rintro rfl;exact diff rfl
  apply le_antisymm
  · by_contra! less
    have w := (h.path.separation x y ne (loss P x y)).mp le_rfl
    apply w
    exact (h _ _ _).mpr (fun j hj => prior j
      (show j < i from lt_of_not_ge (fun k => less.not_ge (hj.trans (s k)))))
  exact (h.path.separation x y ne _).mpr (fun g => diff ((h _ _ _).mp g i le_rfl))

theorem ext_loss (p : Path P) (q : Path Q)
    (eq : ∀ x y, x ≠ y → loss P x y = loss Q x y) : P = Q := by
  funext t
  apply Setoid.ext
  intro x y
  by_cases e : x = y
  · subst y;exact iff_of_true ((P t).refl _) ((Q t).refl _)
  apply not_iff_not.mp
  rw [← p.separation x y e,← q.separation x y e]
  exact iff_of_eq (congrArg (fun z => t ≤ z) (eq x y e))

#print axioms path_iff
#print axioms Reads.first_time
#print axioms ext_loss
end
end Graviterra.ChainFactor
