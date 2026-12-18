import TetraStereo.Combinatorics.GeoFaceSmall

/-! Discarding all outer edge tests. The only side inequality used
below mass 19 is the cap of nine on each centered triple. -/
namespace Zakharov.Actual
open Face

def rows (w : ℕ) := join 25 fun i => if w.testBit i then (2^25-1) <<< (25*i) else 0
def cols (w : ℕ) := join 25 fun j => w <<< (25*j)
def repeatScores (w : ℕ) := join 25 fun a => w <<< (625*a)

theorem repeated {w x y a : ℕ} (ha : a < 25)
    (h : w.testBit (25*x+y) = true) :
    (repeatScores w).testBit (pos x y a) = true := by
  apply join_mem ha
  rw [Nat.testBit_shiftLeft,show pos x y a = 625*a+(25*x+y) by unfold pos;omega,
    Nat.add_sub_cancel_left,h,Bool.and_true,decide_eq_true_eq]
  exact Nat.le_add_right _ _

theorem row_bit {w x y a : ℕ} (hx : x < 25) (hy : y < 25) (ha : a < 25)
    (h : w.testBit x = true) :
    (repeatScores (rows w)).testBit (pos x y a) = true := by
  apply repeated ha
  apply join_mem hx
  rw [if_pos h,Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,
    Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨Nat.le_add_right _ _,hy⟩

theorem col_bit {w x y a : ℕ} (hx : x < 25) (ha : a < 25)
    (h : w.testBit y = true) :
    (repeatScores (cols w)).testBit (pos x y a) = true := by
  apply repeated ha
  apply join_mem hx
  rw [Nat.testBit_shiftLeft,Nat.add_sub_cancel_left,h,Bool.and_true,decide_eq_true_eq]
  exact Nat.le_add_right _ _

def opp (w : ℕ) := w ^^^ (2^25-1)

theorem opp_bit {w i : ℕ} (hi : i<25) (h : w.testBit i = false) :
    (opp w).testBit i = true := by
  rw [opp,Nat.testBit_xor,h,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
  rfl

def limit (w a : ℕ) := w < 2^(625*(a+1))

theorem above {w x y a k : ℕ} (h : w.testBit (pos x y a) = true) (le : limit w k) :
    a ≤ k := by
  by_contra! hn
  have hi : 625*(k+1) ≤ pos x y a := by unfold pos;omega
  have no := Nat.testBit_lt_two_pow (lt_of_lt_of_le le (Nat.pow_le_pow_right (by decide) hi))
  rw [h] at no
  exact Bool.noConfusion no

inductive Tree where
  | stop
  | leaf (p q r : ℕ)
  | rotate (next : Tree)
  | split (w : ℕ) (yes no : Tree)

def Tree.check (cut a b c : ℕ) : Tree → Bool
  | .stop => a == 0 || b == 0 || c == 0
  | .leaf p q r => decide (p+q+r < cut) && a < 2^(625*(p+1)) &&
    b < 2^(625*(q+1)) && c < 2^(625*(r+1))
  | .rotate t => t.check cut b c a
  | .split w t u =>
    t.check cut (a &&& repeatScores (rows w)) b (c &&& repeatScores (cols w)) &&
    u.check cut (a &&& repeatScores (rows (opp w))) b (c &&& repeatScores (cols (opp w)))

theorem Tree.sound {cut a b c x y z p q r : ℕ} {t : Tree}
    (ok : t.check cut a b c = true)
    (hx : x < 25) (hy : y < 25) (hz : z < 25)
    (hp : p < 25) (hq : q < 25) (hr : r < 25)
    (A : a.testBit (pos x y p) = true) (B : b.testBit (pos y z q) = true)
    (C : c.testBit (pos z x r) = true) : p+q+r < cut := by
  induction t generalizing a b c x y z p q r with
  | stop =>
    simp only [check,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with (rfl|rfl)|rfl <;> simp_all
  | leaf m n l =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    have a' := above A (k:=m) ok.1.1.2
    have b' := above B (k:=n) ok.1.2
    have c' := above C (k:=l) ok.2
    omega
  | rotate t ih =>
    rw [check] at ok
    have := ih ok hy hz hx hq hr hp B C A
    omega
  | split w t u ht hu =>
    rw [check,Bool.and_eq_true] at ok
    cases h : w.testBit x with
    | true =>
      apply ht ok.1 hx hy hz hp hq hr _ B
      · rw [Nat.testBit_and,C,col_bit hz hr h];rfl
      · rw [Nat.testBit_and,A,row_bit hx hy hp h];rfl
    | false =>
      have h' := opp_bit hx h
      apply hu ok.2 hx hy hz hp hq hr _ B
      · rw [Nat.testBit_and,C,col_bit hz hr h'];rfl
      · rw [Nat.testBit_and,A,row_bit hx hy hp h'];rfl

assert_kernel_only Tree.sound
end Zakharov.Actual
