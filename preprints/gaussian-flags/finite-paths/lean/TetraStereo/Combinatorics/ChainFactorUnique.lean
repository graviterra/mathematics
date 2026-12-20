import TetraStereo.Combinatorics.ChainFactorPath
import TetraStereo.Combinatorics.ChainFactorTriangular
import Mathlib.Order.WellFounded

/-! # Exact ambiguity of a numbering

Once simultaneous losses are grouped, the number of digits, the
thresholds and their radices are fixed. Triangular changes of labeling
are precisely the changes that leave every observation unaltered.
-/
namespace Graviterra.ChainFactor
noncomputable section
variable {α : Type} {m n : ℕ} {P : ℝ → Setoid α} {t : Fin m → ℝ}

theorem count (s : StrictAnti t) (r : Set.range t = lossSet P) :
    m = Nat.card (lossSet P) := by
  rw [← r, ← Nat.card_congr (Equiv.ofInjective t s.injective), Nat.card_fin]

theorem times_unique {v : Fin m → ℝ} (s : StrictAnti t) (r : Set.range t = lossSet P)
    (z : StrictAnti v) (a : Set.range v = lossSet P) : t = v :=
  (s.range_inj z).mp (r.trans a.symm)

variable {D E : Fin m → Type} {e : α ≃ (∀ i, D i)} {f : α ≃ (∀ i, E i)}

theorem Reads.change (s : StrictAnti t) (u : Reads P t e) (v : Reads P t f) :
    Triangular (e.symm.trans f) := by
  intro j x y
  induction j using Fin.cases with
  | zero =>
    exact iff_of_true (fun _ h => (Nat.not_lt_zero _ h).elim)
      (fun _ h => (Nat.not_lt_zero _ h).elim)
  | succ i =>
    have k := (v.prefixes s i (e.symm x) (e.symm y)).symm.trans
      (u.prefixes s i (e.symm x) (e.symm y))
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at k
    exact k

theorem Reads.iff_triangular (s : StrictAnti t) (u : Reads P t e) :
    Reads P t f ↔ Triangular (e.symm.trans f) := by
  refine ⟨u.change s,?_⟩
  intro h a x y
  have keep (i : Fin m) :
      Same i.succ (f x) (f y) ↔ Same i.succ (e x) (e y) := by
    simpa only [Equiv.trans_apply,Equiv.symm_apply_apply] using h i.succ (e x) (e y)
  rw [u]
  constructor
  · intro q i hi
    exact (keep i).mpr (fun j hj =>
      q j (hi.trans (s.antitone (show j ≤ i from Nat.le_of_lt_succ hj)))) i (Nat.lt_succ_self _)
  intro q i hi
  exact (keep i).mp (fun j hj =>
    q j (hi.trans (s.antitone (show j ≤ i from Nat.le_of_lt_succ hj)))) i (Nat.lt_succ_self _)

theorem widths_unique [Nonempty α] {d b : Fin m → ℕ}
    {e : α ≃ (∀ i, Fin (d i))} {f : α ≃ (∀ i, Fin (b i))}
    (s : StrictAnti t) (u : Reads P t e) (v : Reads P t f) : d = b := by
  obtain ⟨x⟩ := ‹Nonempty α›
  funext i
  simpa only [Nat.card_fin] using Nat.card_congr ((u.change s v).symbol i (e x))

#print axioms count
#print axioms times_unique
#print axioms Reads.iff_triangular
#print axioms widths_unique
end
end Graviterra.ChainFactor
