import TetraStereo.Combinatorics.LossAddAffine

/-! # The zero path on any alphabet

At the boundary itself every pair of distinct letters remains separated.
The path is comparable with every other path, so separation identifies
the full inverse image of the origin.
-/
namespace Graviterra.LossGrid
open CubeAdapt GridMetric SignedSelection Radix Fintype
noncomputable section

def zeroPath (A : Type) (t : ℝ) : Setoid A := if t ≤ 0 then ⊥ else ⊤

theorem zero_rel {A : Type} (t : ℝ) (x y : A) :
    (zeroPath A t).r x y ↔ (t ≤ 0 → x = y) := by
  by_cases ht : t ≤ 0
  · rw [zeroPath,if_pos ht]
    exact ⟨fun e _ => e,fun e => e ht⟩
  rw [zeroPath,if_neg ht]
  exact ⟨fun _ h => (ht h).elim,fun _ => trivial⟩

theorem zero_path (A : Type) : Path (zeroPath A) := by
  apply Seed.coordinatePath (β := fun _ : Unit => A) (Equiv.funUnique Unit A).symm
    (fun _ => 0)
  intro t x y
  rw [zero_rel]
  exact ⟨fun e _ => e,fun e => e ()⟩

theorem zero_loss {A : Type} (x y : A) (ne : x ≠ y) :
    ChainFactor.loss (zeroPath A) x y = 0 := by
  apply eq_of_forall_le_iff
  intro a
  rw [ChainFactor.loss,(zero_path A).separation x y ne,zero_rel]
  exact ⟨fun h => le_of_not_gt fun l => h (fun b => (l.not_ge b).elim),
    fun b e => ne (e b)⟩

variable {A : Type} {P : ℝ → Setoid A}

theorem zero_comparable (P : ℝ → Setoid A) (s t : ℝ) :
    P s ≤ zeroPath A t ∨ zeroPath A t ≤ P s := by
  unfold zeroPath
  split
  · exact Or.inr bot_le
  exact Or.inl le_top

variable [Fintype A] [Nonempty A] {S : SignedSelection.Rules}
  (h : Output S) (c : Clock) (u : ∀ k, Fin (c.width k (card A)) ↪ ℕ)
local notation "G" => realized (Passage.Series.target (Passage.Family.series (Passage.universeOf h)))

theorem zero_read : reading h c u (zero_path A) = origin (G) :=
  loss_zero h c u (zero_path A) zero_loss

theorem read_zero_iff (p : Path P) :
    reading h c u p = origin (G) ↔ P = zeroPath A := by
  rw [← zero_read h c u]
  exact separates h c u p (zero_path A) (zero_comparable P)

theorem read_zero_cuts (p : Path P) :
    reading h c u p = origin (G) ↔
      (∀ t ≤ 0, P t = ⊥) ∧ (∀ t > 0, P t = ⊤) := by
  rw [read_zero_iff]
  constructor
  · rintro rfl
    exact ⟨fun t ht => if_pos ht,fun t ht => if_neg ht.not_ge⟩
  rintro ⟨early,late⟩
  funext t
  unfold zeroPath
  split
  next ht => exact early t ht
  next ht => exact late t (lt_of_not_ge ht)

#print axioms zero_rel
#print axioms zero_path
#print axioms zero_loss
#print axioms zero_comparable
#print axioms zero_read
#print axioms read_zero_iff
#print axioms read_zero_cuts
end
end Graviterra.LossGrid
