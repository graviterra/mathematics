import TetraStereo.Combinatorics.GeoFaceData
import TetraStereo.Combinatorics.GeoFaceFast

/-!
# The three side conditions at an oriented maximum face

A spoke consists of two consecutive bounded multiplicities. The map
(x,y) ↦ 5*x+y is the spoke index. A side consists of two such spokes,
the intervening base edge, the common apex and its own center.

For mass 19 or 20 we use membership in the oriented lift table restricted
to rows which obey the line tests. No prepared graph or score threshold
enters these conditions.
-/
namespace Zakharov.Face

def localRow (m : ℕ) (e : Side) (a i j c : ℕ) : Prop :=
  let t := e.mass a + s i + s j + c
  t ≤ m ∧ c < 5 ∧
    long e.w (i/5) (i%5) a = true ∧ long e.v (j/5) (j%5) a = true ∧
    center (i%5) e.p c = true ∧ center (j%5) e.u c = true ∧
    center (i/5) (j/5) c = true ∧
    (t = 19 → (word19 (e.key a)).testBit (pos i j c) = true) ∧
    (t = 20 → (word20 (e.key a)).testBit (pos i j c) = true)

theorem shift {t d b i j c : ℕ}
    (ht : d + s i + s j + c = t)
    (hb : b.testBit (pos i j c) = true) :
    (b <<< (625*(t-d))).testBit (pos i j (H i j c)) = true := by
  have eq : pos i j (H i j c) = 625*(t-d) + pos i j c := by unfold pos H; omega
  rw [Nat.testBit_shiftLeft,eq,Nat.add_sub_cancel_left,hb,Bool.and_true,
    decide_eq_true_eq]
  exact Nat.le_add_right _ _

theorem row_bit {m a i j c : ℕ} {e : Side} (hm : m ≤ 20) (hi : i<25) (hj : j<25)
    (h : localRow m e a i j c) :
    (fastSmall e a ||| large m a e).testBit (pos i j (H i j c)) = true := by
  obtain ⟨ht,hc,h1,h2,h3,h4,h5,h19,h20⟩ := h
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases step : e.mass a + s i + s j + c ≤ 18
  · rw [fast_eq]
    exact Or.inl (small_ok e hi hj hc h1 h2 h3 h4 h5 step)
  right
  simp only [large,Nat.testBit_or,Bool.or_eq_true]
  by_cases step19 : e.mass a + s i + s j + c = 19
  · exact Or.inl (shift step19 (h19 step19))
  have step20 : e.mass a + s i + s j + c = 20 := by omega
  have eq : m = 20 := by omega
  rw [if_pos (beq_iff_eq.mpr eq)]
  exact Or.inr (shift step20 (h20 step20))

structure Layers (n m key : ℕ) where
  apex : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  bound : m ≤ 20
  upper : apex < 5
  hi : i < 25
  hj : j < 25
  hk : k < 25
  ab : localRow m (sideAB key) apex i j a
  bc : localRow m (sideBC key) apex j k b
  ca : localRow m (sideCA key) apex k i c
  total : n = m + apex + s i + s j + s k + a + b + c

assert_kernel_only row_bit
end Zakharov.Face
