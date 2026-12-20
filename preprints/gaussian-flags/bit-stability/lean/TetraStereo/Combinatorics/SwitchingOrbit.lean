import TetraStereo.Combinatorics.SwitchingLevels
import TetraStereo.Combinatorics.SwitchingDeck

/-! # The selector has the same joint geometry with every individual arm -/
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

lemma agree_add (s : Finset ι) (a : ι) (x y : Bits ι) :
    Agree (insert a s) x y ↔ Agree s x y ∧ x a = y a := by
  simp [Agree,and_comm]

lemma agree_base (x y : Bits ι) :
    Agree d.base x y ↔ (d.ctx x = d.ctx y ∧ x d.a = y d.a) := by
  rw [base,agree_add]
  simp [Agree,ctx,funext_iff]

lemma agree_arm (j : J) (x y : Bits ι) :
    Agree (d.arm j) x y ↔ (d.ctx x = d.ctx y ∧ x d.a = y d.a) ∧
      x (d.pool j) = y (d.pool j) := by
  rw [arm,agree_add,d.agree_base]

def select : α := d.shuffle (fun _ => blank) id

lemma choose (x : Bits ι) : d.select.symm x (d.pool blank) = x (d.pool (d.ctx x)) := by
  change d.edit id (fun _ => blank) id x (d.pool blank) = _
  rw [edit_pool]
  simp

lemma selected (x y : Bits ι) :
    Agree (d.arm blank) (d.select.symm x) (d.select.symm y) ↔
    (d.ctx x = d.ctx y ∧ x d.a = y d.a) ∧ x (d.pool (d.ctx x)) = y (d.pool (d.ctx y)) := by
  rw [agree_arm,choose,choose]
  simp [select,shuffle]

lemma exchange_base (j : J) (x y : Bits ι) :
    Agree d.base (d.exchange j x) (d.exchange j y) ↔ Agree d.base x y := by
  rw [agree_base,agree_base]
  simp [exchange]

lemma exchange_coord (j : J) (x : Bits ι) :
    d.exchange j x (d.pool j) = x (d.pool blank) := by
  change d.edit (Equiv.swap blank j) (fun _ => blank) (fun _ => j) x (d.pool j) = _
  rw [edit_pool]
  simp

lemma track (j : J) (x : Bits ι) :
    d.exchange j x (d.pool (d.ctx (d.exchange j x))) = x (d.pool (d.ctx x)) := by
  change d.edit (Equiv.swap blank j) (fun _ => blank) (fun _ => j) x _ = _
  rw [edit_pool]
  simp [exchange]

variable [Fintype ι]

lemma exchange_select (j : J) :
    panel h u (d.exchange j*d.select) (d.arm blank) = panel h u d.select (d.arm blank) := by
  apply same_panel
  intro x y
  change Agree _ (d.select.symm (d.exchange j x)) (d.select.symm (d.exchange j y)) ↔ _
  rw [selected,selected,track,track,← agree_base,← agree_base,d.exchange_base]

theorem constant_cost (j : J) :
    sq (G) (panel h u d.select (d.arm blank)) (panel h u 1 (d.arm j)) =
    sq (G) (panel h u d.select (d.arm blank)) (panel h u 1 (d.arm blank)) := by
  have ej : panel h u (d.exchange j) (d.arm blank) = panel h u 1 (d.arm j) :=
    insert_coord h u _ d.base _ _ (d.out blank) (d.out j) (d.exchange_coord j)
      (invariant h u (d.exchange_base j))
  have z := shift_sq h u (d.exchange j) d.select 1 (d.arm blank) (d.arm blank)
  rw [exchange_select,mul_one,ej] at z
  exact z

#print axioms exchange_select
#print axioms constant_cost
end Deck
end
end Graviterra.Switching
