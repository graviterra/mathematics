import TetraStereo.Combinatorics.LeapTrioBounds
import TetraStereo.Combinatorics.LeapTrioParity
import TetraStereo.Combinatorics.LeapTrioGrid
import TetraStereo.Combinatorics.LeapTrioThree
import TetraStereo.Combinatorics.LeapTrioSeven

/-! # Equal triples cannot come from different prime periods -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
open Finset Defect
variable {w v : ZMod 210 → Bool} {x y : ℕ → Bool} {p j W : ℕ}


theorem own (src : PrimeWord 210 p x) (loss : Close x w 29) (e : upCount w = W)
    (s : W ≤ 105) (h : p=5 ∨ p=7) : low p (weight p x) W ≤ mom w p := by
  have a := own_bound src loss rfl e s h
  change floorNum p (weight p x) W ≤ _ at a
  have pos := Nat.mul_pos src.2.2.2.1 (Nat.sub_pos_of_lt src.2.2.2.2)
  rw [low,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul pos,Nat.succ_mul,Nat.mul_comm (mom w p)]
  omega

theorem other (src : PrimeWord 210 p x) (loss : Close x w 29) (e : upCount w = W)
    (h : j=5 ∨ j=7) (ne : j ≠ p) : mom w j ≤ high p j (weight p x) W := by
  unfold high
  dsimp only
  split
  next k =>
    obtain ⟨rfl,rfl,a,rfl⟩ := k
    exact bound43 src loss a e
  exact le_min (cross_bound src loss rfl e h ne).1 (cross_bound src loss rfl e h ne).2

structure Same (w v : ZMod 210 → Bool) (W : ℕ) : Prop where
  left : upCount w = W
  right : upCount v = W
  size : W ≤ 105
  f : 5*mom w 5 + (imbalance v)^2 = 5*mom v 5 + (imbalance w)^2
  g : 7*mom w 7 + (imbalance v)^2 = 7*mom v 7 + (imbalance w)^2

theorem Same.residue (h : Same w v W) :
    (imbalance w)^2%5=(imbalance v)^2%5 ∧ (imbalance w)^2%7=(imbalance v)^2%7 := by
  have := h.f
  have := h.g
  omega

theorem small_sign (src : PrimeWord 210 p x) (loss : Close x w 29) (ne : p ≠ 2) :
    imbalance w ∈ List.range 30 ∧ (imbalance w)^2 ≤ 841 := by
  have a := parity_bound src loss
  rw [if_neg ne] at a
  exact ⟨List.mem_range.mpr (by omega),Nat.pow_le_pow_left a 2⟩

theorem exclude_two (h : Same w v W) (a : PrimeWord 210 2 x) (b : PrimeWord 210 j y)
    (u : Close x w 29) (z : Close y v 29) (ne : j ≠ 2) : False := by
  have c : weight 2 x = 1 := by have := a.2.2.2; omega
  have d := (constraints a.2.1 a.2.2 u).1
  have r := other a u h.left (.inl rfl : 5=5 ∨ 5=7) (by decide)
  rw [h.left,c] at d
  rw [c] at r
  have num := two_grid W (List.mem_range.mpr (Nat.lt_succ_of_le h.size)) d
  have s := (small_sign b z ne).2
  have t : 76 ≤ imbalance w := parity_bound a u
  have sq := Nat.pow_le_pow_left t 2
  have cs : (∑ i, counts v 5 i)^2 ≤ 5*mom v 5 := by
    simpa [mom] using sum_mul_sq_le_sq_mul_sq univ (fun _ => 1) (counts v 5)
  rw [sum_counts v (by decide : 5 ∣ 210),h.right] at cs
  have := h.f
  omega

theorem exceptional (h : Same w v 41) (a : PrimeWord 210 3 x) (b : PrimeWord 210 7 y)
    (u : Close x w 29) (z : Close y v 29) (k : weight 3 x = 1) (l : weight 7 y = 1) : False := by
  have r := other a u h.left (.inr rfl : 7=5 ∨ 7=7) (by decide)
  have o := own b z h.right h.size (.inr rfl)
  rw [k,show high 3 7 1 41 = 410 by decide] at r
  rw [l,show low 7 1 41 = 508 by decide] at o
  have e := h.g
  have f := h.f
  have i := (parity w).2
  have j := (parity v).2
  rw [h.left] at i
  rw [h.right] at j
  obtain ⟨m,n⟩ := endpoint _ (small_sign a u (by decide)).1 _ (small_sign b z (by decide)).1
    i j h.residue.1 h.residue.2 (by omega)
  rw [m,n] at e f
  have c := three_forced a k u h.left (by omega)
  have sum := (parity_sum v).trans h.right
  unfold imbalance at n
  exact seven_ne_505 b l z h.right (by omega) (by omega)

theorem exclude_three (h : Same w v W) (a : PrimeWord 210 3 x) (b : PrimeWord 210 j y)
    (u : Close x w 29) (z : Close y v 29) (hj : j=5 ∨ j=7) : False := by
  have d := (constraints a.2.1 a.2.2 u).1
  have e := (constraints b.2.1 b.2.2 z).1
  rw [h.left] at d
  rw [h.right] at e
  have r := other a u h.left hj (by omega)
  have o := own b z h.right h.size hj
  have s := (small_sign b z (by omega)).2
  have g := h.g
  have f := h.f
  rcases three_grid _ (by simp; omega : j ∈ ([5,7] : List ℕ))
      _ (List.mem_range.mpr a.2.2.2.2) a.2.2.2.1
      _ (List.mem_range.mpr b.2.2.2.2) b.2.2.2.1
      W (List.mem_range.mpr (Nat.lt_succ_of_le h.size)) d e with num|⟨rfl,k,l,rfl⟩
  · rcases hj with rfl|rfl <;> omega
  exact exceptional h a b u z k l

theorem exclude_five (h : Same w v W) (a : PrimeWord 210 5 x) (b : PrimeWord 210 7 y)
    (u : Close x w 29) (z : Close y v 29) : False := by
  have d := (constraints a.2.1 a.2.2 u).1
  have e := (constraints b.2.1 b.2.2 z).1
  rw [h.left] at d
  rw [h.right] at e
  have r := other a u h.left (.inr rfl : 7=5 ∨ 7=7) (by decide)
  have o := own b z h.right h.size (.inr rfl)
  have s := other b z h.right (.inl rfl : 5=5 ∨ 5=7) (by decide)
  have t := own a u h.left h.size (.inl rfl)
  have g := h.g
  have f := h.f
  obtain ⟨k,l⟩ := five_grid _ (List.mem_range.mpr a.2.2.2.2) a.2.2.2.1
      _ (List.mem_range.mpr b.2.2.2.2) b.2.2.2.1 W (List.mem_range.mpr (Nat.lt_succ_of_le h.size)) d e
  have i := (parity w).2
  have j := (parity v).2
  rw [h.left] at i
  rw [h.right] at j
  have gap := discrete _ (small_sign a u (by decide)).1 _ (small_sign b z (by decide)).1
    (i.trans j.symm) h.residue.1 h.residue.2 (by omega)
  rw [i] at gap
  omega

assert_kernel_only exclude_two
assert_kernel_only exclude_three
assert_kernel_only exclude_five
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
