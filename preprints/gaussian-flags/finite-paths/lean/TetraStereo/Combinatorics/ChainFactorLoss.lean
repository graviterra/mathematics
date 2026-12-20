import TetraStereo.Combinatorics.ChainFactorRange
import TetraStereo.Combinatorics.CubeAdaptPaths

/-! # Actual loss blocks, including all ties at their threshold

For a path, the added endpoint levels are already present. Every
successive split of its tower has one intrinsic loss time. This time
can be recovered from any pair separated at exactly that split.
-/
namespace Graviterra.ChainFactor
open CubeAdapt
noncomputable section
variable {α : Type} {m : ℕ} {P : ℝ → Setoid α}

theorem path_tower [Finite α] (p : Path P) :
    ∃ (m : ℕ) (T : Tower α m), Set.range T.level = Set.range P := by
  obtain ⟨m,T,e⟩ := enumerate (fun i j => (le_total i j).imp
    (fun h => p.chain h) (fun h => p.chain h)) p.uniform
  obtain ⟨t,u⟩ := p.early
  obtain ⟨s,v⟩ := p.late
  have early : (⊥ : Setoid α) ∈ Set.range P := ⟨t,bot_unique u⟩
  have late : (⊤ : Setoid α) ∈ Set.range P := ⟨s,Setoid.eq_top_iff.mpr v⟩
  exact ⟨m,T,e.trans (by unfold levels;rw [Set.insert_eq_of_mem early,Set.insert_eq_of_mem late])⟩

def loss (P : ℝ → Setoid α) (x y : α) := sSup {a : ℝ | ¬ (P a).r x y}

namespace Tower
variable (T : Tower α m) (h : Set.range P ⊆ Set.range T.level)

def time (P : ℝ → Setoid α) (i : Fin m) := sSup {a : ℝ | P a ≤ T.level i.succ}

include h

theorem detect (i : Fin m) {x y : α} (a : (T.level i.castSucc).r x y)
    (b : ¬ (T.level i.succ).r x y) (t : ℝ) :
    P t ≤ T.level i.succ ↔ ¬ (P t).r x y := by
  refine ⟨fun e v => b (e v),fun v => ?_⟩
  obtain ⟨j,eq⟩ := h (Set.mem_range_self t)
  rw [← eq] at v ⊢
  apply T.order.antitone
  by_contra! w
  have w' : j ≤ i.castSucc := Nat.le_of_lt_succ w
  exact v (T.order.antitone w' a)

theorem time_eq (i : Fin m) {x y : α} (a : (T.level i.castSucc).r x y)
    (b : ¬ (T.level i.succ).r x y) : T.time P i = loss P x y :=
  congrArg sSup (Set.ext fun t => T.detect h i a b t)

theorem cut (p : Path P) (i : Fin m) (t : ℝ) :
    t ≤ T.time P i ↔ P t ≤ T.level i.succ := by
  obtain ⟨x,y,a,b⟩ := T.separates i
  have ne : x ≠ y := by rintro rfl;exact b ((T.level i.succ).refl _)
  rw [T.time_eq h i a b,loss,p.separation _ _ ne,T.detect h i a b]

theorem anti (p : Path P) : Antitone (T.time P) := by
  intro i j e
  exact (T.cut h p i _).mpr (((T.cut h p j _).mp le_rfl).trans
    (T.order.antitone (Fin.succ_le_succ_iff.mpr e)))

theorem strict (back : Set.range T.level ⊆ Set.range P) (p : Path P) : StrictAnti (T.time P) := by
  intro i j e
  obtain ⟨t,r⟩ := back (Set.mem_range_self i.succ)
  have q := (T.cut h p i t).mpr r.le
  apply lt_of_lt_of_le _ q
  rw [← not_le,T.cut h p j,r]
  exact (T.order (Fin.succ_lt_succ_iff.mpr e)).not_ge

theorem reads [Finite α] (p : Path P) (a : α) (t : ℝ) (x y : α) :
    (P t).r x y ↔ ∀ i, t ≤ T.time P i → T.encode a x i = T.encode a y i := by
  obtain ⟨j,e⟩ := h (Set.mem_range_self t)
  have eq (i : Fin m) : t ≤ T.time P i ↔ i.val < j.val := by
    rw [T.cut h p,← e]
    exact T.order.le_iff_ge
  simp_rw [eq]
  rw [← e]
  exact T.adapted a j x y

#print axioms cut
#print axioms anti
#print axioms strict
#print axioms reads
end Tower
#print axioms path_tower
end
end Graviterra.ChainFactor
