import TetraStereo.Combinatorics.SwitchingOrbit

/-! # Fold all nonzero contexts onto one companion bit -/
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

def fold (j : J) : α := d.shuffle (fun _ => j) (fun w => if w = blank then j else w)
def turn (j : J) : α := d.shuffle (fun _ => blank) (fun w => if w = blank then blank else j)

lemma fold_keep {j : J} (e : j ≠ blank) (x : Bits ι) :
    d.fold j x (d.pool blank) = x (d.pool blank) := by
  change d.edit id (fun _ => j) (fun w => if w = blank then j else w) x _ = _
  rw [edit_pool]
  by_cases h : d.ctx x = blank
  · simp [h]
  simp [h,Equiv.swap_apply_of_ne_of_ne (Ne.symm e) (Ne.symm h)]

lemma folded (j : J) (x : Bits ι) :
    d.fold j x (d.pool (d.ctx x)) = d.turn j x (d.pool blank) := by
  change d.edit id (fun _ => j) (fun w => if w = blank then j else w) x _ =
    d.edit id (fun _ => blank) (fun w => if w = blank then blank else j) x _
  rw [edit_pool,edit_pool]
  by_cases h : d.ctx x = blank <;> simp [h]

lemma base_shuffle (f g : J → J) (x y : Bits ι) :
    Agree d.base (d.shuffle f g x) (d.shuffle f g y) ↔ Agree d.base x y := by
  rw [agree_base,agree_base]
  simp [shuffle]

lemma turn_both (j : J) (x y : Bits ι) :
    Agree (d.both j) (d.turn j x) (d.turn j y) ↔ Agree (d.both j) x y := by
  rw [both,agree_add,agree_add,agree_arm,agree_arm]
  simp only [turn,shuffle,Equiv.coe_fn_mk,edit_ctx,edit_a,id_eq,edit_pool]
  by_cases e : d.ctx x = d.ctx y
  · by_cases t : d.ctx y = blank <;> simp [e,t,and_assoc,and_comm,and_left_comm]
  simp [e]

variable [Fintype ι]

lemma fold_arm {j : J} (e : j ≠ blank) :
    panel h u (d.fold j) (d.arm blank) = panel h u 1 (d.arm blank) := by
  apply insert_coord h u _ d.base _ _ (d.out _) (d.out _) (d.fold_keep e)
  exact invariant h u (d.base_shuffle _ _)

lemma fold_select (j : J) :
    panel h u (d.fold j * d.select) (d.arm blank) = panel h u (d.turn j) (d.arm blank) := by
  apply same_panel
  intro x y
  change Agree _ (d.select.symm (d.fold j x)) (d.select.symm (d.fold j y)) ↔
    Agree _ (d.turn j x) (d.turn j y)
  rw [selected,agree_arm]
  have ctxf (z : Bits ι) : d.ctx (d.fold j z) = d.ctx z := by simp [fold,shuffle]
  rw [← agree_base,← agree_base,ctxf,ctxf,folded,folded]
  unfold fold turn
  rw [base_shuffle,base_shuffle]

theorem fold_cost {j : J} (e : j ≠ blank) :
    sq (G) (panel h u 1 (d.arm blank)) (panel h u (d.turn j) (d.arm blank)) =
    sq (G) (panel h u d.select (d.arm blank)) (panel h u 1 (d.arm blank)) := by
  have z := shift_sq h u (d.fold j) d.select 1 (d.arm blank) (d.arm blank)
  rw [fold_select,mul_one,d.fold_arm h u e,sq_symm] at z
  exact z

#print axioms turn_both
#print axioms fold_cost
end Deck
end
end Graviterra.Switching
