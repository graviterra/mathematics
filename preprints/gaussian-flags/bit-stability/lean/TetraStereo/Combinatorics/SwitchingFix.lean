import TetraStereo.Combinatorics.SwitchingFold

/-! # The exceptional swap fixes two different observations and a common signed direction -/
namespace Graviterra.Switching
open GridMetric RankForcing RankForcing.Table SignedSelection Replication BorrowedBit
noncomputable section
variable {ι : Type} [DecidableEq ι] {n : ℕ}
  {S : Rules} (h : Output S) (u : ι ↪ ℕ)
local notation "G" => realized S
local notation "J" => Bits (Fin n)
local notation "α" => Equiv.Perm (Bits ι)
open scoped Classical
namespace Deck
variable (d : Deck ι n)
open CubePaths

def jump : α := FairBridge.swapIf d.c d.a (d.pool blank) d.ca (fun j => (d.pc _ j).symm)

lemma jump_ctx (x : Bits ι) : d.ctx (d.jump x) = d.ctx x := funext fun i =>
  FairBridge.swapOn_controls d.c d.a (d.pool blank) d.ca (fun j => (d.pc _ j).symm) x i

lemma jump_at (x : Bits ι) (i : ι) : d.jump x i =
    if d.ctx x = blank then x (Equiv.swap d.a (d.pool blank) i) else x i := by
  change FairBridge.swapOn _ _ _ _ _ = _
  simp only [FairBridge.swapOn,ctx,blank,funext_iff,Function.comp_apply]

lemma jump_arm (x y : Bits ι) :
    Agree (d.arm blank) (d.jump x) (d.jump y) ↔ Agree (d.arm blank) x y := by
  rw [agree_arm,agree_arm,jump_ctx,jump_ctx]
  by_cases e : d.ctx x = d.ctx y
  · by_cases t : d.ctx y = blank <;> simp [jump_at,e,t,and_comm]
  simp [e]

lemma jump_rest {i : ι} (hi : i ∉ d.arm blank) (x : Bits ι) : d.jump x i = x i := by
  have h : i ≠ d.a := by rintro rfl; simp [arm,base] at hi
  have q : i ≠ d.pool blank := by rintro rfl; simp [arm] at hi
  simp [jump_at,Equiv.swap_apply_of_ne_of_ne h q]

lemma jump_both {j : J} (e : j ≠ blank) (x y : Bits ι) :
    Agree (d.both j) (d.jump x) (d.jump y) ↔ Agree (d.both j) x y := by
  have b : d.pool j ∉ d.arm blank := by simp [arm,d.pool.injective.eq_iff,e]
  rw [both,agree_add,agree_add,jump_arm,d.jump_rest b,d.jump_rest b]

lemma turn_read (j : J) (x : Bits ι) :
    d.turn j x (d.pool blank) =
    x (d.pool (if d.ctx x = blank then blank else j)) := by
  change d.edit id (fun _ => blank) (fun w => if w = blank then blank else j) x _ = _
  rw [edit_pool]
  simp

lemma after_turn (j : J) (x y : Bits ι) :
    Agree (d.arm blank) (d.turn j x) (d.turn j y) ↔
    (d.ctx x = d.ctx y ∧ x d.a = y d.a) ∧
    x (d.pool (if d.ctx x = blank then blank else j)) =
    y (d.pool (if d.ctx y = blank then blank else j)) := by
  rw [agree_arm,turn_read,turn_read,← agree_base]
  unfold turn
  rw [base_shuffle,agree_base]

variable [Fintype ι]

theorem jump_turn (j : J) :
    panel h u (d.jump * d.turn j) (d.arm blank) = panel h u (d.turn j) (d.arm blank) := by
  apply same_panel
  intro x y
  change Agree _ (d.turn j (d.jump x)) (d.turn j (d.jump y)) ↔
    Agree _ (d.turn j x) (d.turn j y)
  rw [after_turn,after_turn,jump_ctx,jump_ctx]
  by_cases e : d.ctx x = d.ctx y
  · by_cases t : d.ctx y = blank <;> simp [jump_at,e,t,and_comm]
  simp [e]

theorem jump_negative (j : J) :
    schedule h u d.jump (-indicator (d.both j)) = schedule h u 1 (-indicator (d.both j)) := by
  have z : -indicator (d.both j) = (fun _ => (-1:ℝ)) + indicator (d.both j)ᶜ := by
    funext i
    by_cases a : i ∈ d.both j <;> simp [indicator,a]
  rw [z,identity,chart_eq]
  exact (constants (family h u).product calibrated_half (p := d.jump) (-1)).add
    (inside _ _ fun i hi x => d.jump_rest (fun l => Finset.mem_compl.mp hi
      (Finset.mem_insert_of_mem l)) x)

#print axioms jump_arm
#print axioms jump_turn
#print axioms jump_negative
end Deck
end
end Graviterra.Switching
