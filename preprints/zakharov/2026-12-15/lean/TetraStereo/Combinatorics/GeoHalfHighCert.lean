import TetraStereo.Combinatorics.GeoHalfBound

/-!
# Widths 5 to 10: certifying two horizontal cuts

Each cut admits at most two possible even bands through the segment
joining the bottom and top labels. Once the bands are fixed the
remaining sites must fit a narrower vertical or diagonal strip.
At each integer height it suffices to test the first excluded
abscissa on each side by monotonicity.
-/
namespace Zakharov.Slice.High
open Finset

structure Frame where
  X : ℤ
  Y : ℤ
  d : ℤ
  w : ℤ

structure Cut where
  k : ℤ
  base : ℤ

structure Strip where
  flip : Bool
  t : ℤ

structure Plan where
  left : Cut
  right : Cut
  goal : Fin 2 → Fin 2 → Strip

namespace Frame
variable (F : Frame)

def topX := F.X + F.d
def topY := F.Y + F.w
def cross (c : Cut) := F.X*(F.topY - 2*c.k) + F.topX*(2*c.k - F.Y)

def valid (c : Cut) :=
  F.Y < 2*c.k ∧ 2*c.k < F.topY ∧
  2*c.base*F.w < F.cross c ∧ F.cross c < (2*c.base+4)*F.w

def meets (c : Cut) (a : ℤ) :=
  2*a*F.w ≤ F.cross c ∧ F.cross c ≤ (2*a+2)*F.w

def above (c : Cut) (a x y : ℤ) :=
  (y ≤ 2*c.k → 2*a*(F.topY-y) ≤ x*(F.topY-2*c.k)+F.topX*(2*c.k-y)) ∧
  (2*c.k ≤ y → 2*a*(y-F.Y) ≤ F.X*(y-2*c.k)+x*(2*c.k-F.Y))

def below (c : Cut) (a x y : ℤ) :=
  (y ≤ 2*c.k → x*(F.topY-2*c.k)+F.topX*(2*c.k-y) ≤ (2*a+2)*(F.topY-y)) ∧
  (2*c.k ≤ y → F.X*(y-2*c.k)+x*(2*c.k-F.Y) ≤ (2*a+2)*(y-F.Y))

def lead (s : Strip) (y : ℤ) := if s.flip then y-s.t-F.w+1 else s.t

def walls (p : Plan) (i j : Fin 2) (y : ℤ) :=
  let L := F.lead (p.goal i j) y
  let a := p.left.base + (i.val:ℤ)
  let b := p.right.base + (j.val:ℤ)
  ¬ (F.above p.left a (L-1) y ∧ F.above p.right b (L-1) y) ∧
  ¬ (F.below p.left a (L+F.w) y ∧ F.below p.right b (L+F.w) y)

def accepts (p : Plan) :=
  F.valid p.left ∧ F.valid p.right ∧
  ∀ i j : Fin 2, F.meets p.left (p.left.base + (i.val:ℤ)) →
    F.meets p.right (p.right.base + (j.val:ℤ)) →
    ∀ s : Fin 11, (s.val:ℤ) ≤ F.w → F.walls p i j (F.Y + s.val)

instance (p : Plan) : Decidable (F.accepts p) := by
  unfold accepts valid meets walls
  dsimp only
  unfold above below
  infer_instance

theorem above_mono {c : Cut} (vc : F.valid c) {a x x' y : ℤ}
    (hx : F.above c a x y) (le : x ≤ x') : F.above c a x' y :=
  ⟨fun h => (hx.1 h).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr vc.2.1.le)) _),
   fun h => (hx.2 h).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr vc.1.le)) _)⟩

theorem below_mono {c : Cut} (vc : F.valid c) {a x x' y : ℤ}
    (hx : F.below c a x y) (le : x' ≤ x) : F.below c a x' y :=
  ⟨fun h => le_trans (add_le_add_left
      (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr vc.2.1.le)) _) (hx.1 h),
   fun h => le_trans (add_le_add_right
      (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr vc.1.le)) _) (hx.2 h)⟩

theorem possibilities {c : Cut} (hc : F.valid c) (a : ℤ) (ok : F.meets c a) :
    ∃ i : Fin 2, a = c.base + (i.val:ℤ) := by
  have w : 0 < F.w := by
    have := hc.1
    have := hc.2.1
    unfold topY at *
    omega
  have low : c.base ≤ a := by
    by_contra! lo
    have := mul_le_mul_of_nonneg_right (show 2*a+2 ≤ 2*c.base by omega) w.le
    exact (lt_irrefl _ (hc.2.2.1.trans_le (ok.2.trans this)))
  have high : a < c.base + 2 := by
    by_contra! hi
    have := mul_le_mul_of_nonneg_right (show 2*c.base+4 ≤ 2*a by omega) w.le
    exact (lt_irrefl _ (hc.2.2.2.trans_le (this.trans ok.1)))
  exact ⟨⟨(a-c.base).toNat,by omega⟩,by dsimp; omega⟩

theorem narrow {p : Plan} (hp : F.accepts p) (short : F.w ≤ 10)
    (i j : Fin 2) (left : F.meets p.left (p.left.base + (i.val:ℤ)))
    (right : F.meets p.right (p.right.base + (j.val:ℤ)))
    (x y : ℤ) (range : F.Y ≤ y ∧ y ≤ F.topY)
    (A : F.above p.left (p.left.base + (i.val:ℤ)) x y)
    (B : F.below p.left (p.left.base + (i.val:ℤ)) x y)
    (C : F.above p.right (p.right.base + (j.val:ℤ)) x y)
    (D : F.below p.right (p.right.base + (j.val:ℤ)) x y) :
    F.lead (p.goal i j) y ≤ x ∧ x < F.lead (p.goal i j) y + F.w := by
  unfold topY at range
  have bar : F.walls p i j y := by
    have h := hp.2.2 i j left right ⟨(y-F.Y).toNat,by omega⟩ (by dsimp; omega)
    rwa [show F.Y + (↑(⟨(y-F.Y).toNat,by omega⟩ : Fin 11).val : ℤ) = y by dsimp; omega] at h
  constructor
  · by_contra! lo
    exact bar.1 ⟨F.above_mono hp.1 A (by omega),F.above_mono hp.2.1 C (by omega)⟩
  · by_contra! hi
    exact bar.2 ⟨F.below_mono hp.1 B hi,F.below_mono hp.2.1 D hi⟩

assert_kernel_only narrow
assert_kernel_only possibilities
end Frame
end Zakharov.Slice.High
