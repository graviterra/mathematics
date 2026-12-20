import TetraStereo.Combinatorics.FairBridgeSelector

/-! # Selector actions on schedules and their two-step comparison -/
namespace Graviterra.FairBridge
open Fintype SignedOrbit SignedSelection GridMetric BorrowedBit RankForcing RankForcing.Table
open scoped Classical
noncomputable section
variable {S : Rules} (h : Output S)
local notation "G" => realized S

theorem via (A B C : Flag (termRank S)) : sq (G) A B ≤ 2 * sq (G) A C + 2 * sq (G) B C := by
  have s := cat (G) A B C
  rw [sq_symm _ C A,sq_symm _ C B] at s
  linarith only [s, cost_nonneg (G) C (GridMetric.half (G) A B)]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι ↪ ℕ)

theorem schedule_add (p : Equiv.Perm (Bits ι)) (x y : ι → ℝ) :
    schedule h u p (x+y) = plus (G) (schedule h u p x) (schedule h u p y) := by
  unfold schedule mixed relabel
  rw [(standardFlat h u).add,coneSum,act_add]

theorem schedule_single (p : Equiv.Perm (Bits ι)) (i : ι) :
    schedule h u p (CubePaths.signed {i} true) = wire h (lifted u p) (u i) true := by
  unfold schedule mixed
  rw [flat_single,wire_relabel,mul_one]

theorem same_answers (p q : Equiv.Perm (Bits ι)) (x : ι → ℝ) (pos : ∀ i, 0 ≤ x i)
    (eq : ∀ i, x i ≠ 0 → ∀ y, p.symm y i = q.symm y i) :
    schedule h u p x = schedule h u q x := by
  apply (sq_sep (G) _ _).mp
  refine le_antisymm ?_ (cost_nonneg _ _ _)
  refine (equal_cost h u u (lifted u p) (lifted u q) x pos (δ := 0) ?_).trans
    (by rw [mul_zero])
  intro i hi
  have r : answer p i ∘ chart u = answer q i ∘ chart u := funext fun y => eq i hi _
  have a := wire_reads u p i
  rw [r] at a
  unfold wire
  rw [a.unique (wire_reads u q i),sq_same]

theorem translated (p q r : Equiv.Perm (Bits ι)) (x y : ι → ℝ) :
    sq (G) (schedule h u (p*q) x) (schedule h u (p*r) y) =
    sq (G) (schedule h u q x) (schedule h u r y) := by
  unfold schedule mixed
  rw [lifted_mul,lifted_mul,relabel_mul,relabel_mul]
  exact (rigid (R := S) ⟨_,h.action _⟩).iso _ _

#print axioms via
#print axioms schedule_add
#print axioms schedule_single
#print axioms same_answers
#print axioms translated
end
end Graviterra.FairBridge
