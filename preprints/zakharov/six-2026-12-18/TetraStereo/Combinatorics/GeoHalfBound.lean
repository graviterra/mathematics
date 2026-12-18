import TetraStereo.Combinatorics.GeoMidSlice

/-!
# Width bound from a single horizontal cut

Measure the upper excess from the higher endpoint and the lower
excess from the lower endpoint. At a cut at least h away from both
ends, their sum times h is at most twice the vertical width.
-/
namespace Zakharov.Slice
variable {m : ℕ} {x y : Row (Fin m)} {o t : Fin m}

def Bands (x y : Row (Fin m)) :=
  ∀ k : ℤ, (∃ i, y i < 2*k) → (∃ j, 2*k < y j) →
    ∃ a : ℤ, ∀ i j, y i ≤ 2*k → 2*k ≤ y j →
      2*a*(y j-y i) ≤ x i*(y j-2*k)+x j*(2*k-y i) ∧
      x i*(y j-2*k)+x j*(2*k-y i) ≤ (2*a+2)*(y j-y i)

theorem upper_cut (range : ∀ i, y o ≤ y i ∧ y i ≤ y t) (dx : x o ≤ x t)
    {r h u : ℤ} (pos : 0 < h) (lo : h ≤ r-y o) (hi : h ≤ y t-r)
    (upper : ∀ i j, y i ≤ r → r ≤ y j →
      x i*(y j-r)+x j*(r-y i) ≤ u*(y j-y i)) (i : Fin m) :
    h*(x i-x t) ≤ u*(y t-y o) - (x o*(y t-r)+x t*(r-y o)) := by
  have base := upper o t (by omega) (by omega)
  have ub : x o ≤ u := by
    by_contra! hu
    have a := mul_pos (sub_pos.mpr hu) (show 0 < y t - y o by omega)
    have b := mul_nonneg (sub_nonneg.mpr dx) (show 0 ≤ r-y o by omega)
    linarith only [base,a,b]
  by_cases e : x i ≤ x t
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr e))
      (sub_nonneg.mpr base)
  obtain ⟨left,right⟩ := range i
  rcases le_total (y i) r with low|high
  · have cut := upper i t low (by omega)
    have ut : x t ≤ u := by
      by_contra! hu
      have a := mul_pos (sub_pos.mpr hu) (show 0 < y t - y i by omega)
      have b := mul_pos (show 0 < x i - x t by omega) (show 0 < y t-r by omega)
      linarith only [cut,a,b]
    have a := mul_nonneg (sub_nonneg.mpr ut) (sub_nonneg.mpr left)
    have b := mul_nonneg (sub_nonneg.mpr dx) (show 0 ≤ y t-r by omega)
    have c := mul_le_mul_of_nonneg_right hi (show 0 ≤ x i-x t by omega)
    linarith only [cut,a,b,c]
  · have cut := upper o i (by omega) high
    have a := mul_nonneg (sub_nonneg.mpr ub) (sub_nonneg.mpr right)
    have c := mul_le_mul_of_nonneg_right lo (show 0 ≤ x i-x t by omega)
    linarith only [cut,a,c]

theorem cut_bound (bands : Bands x y)
    (range : ∀ i, y o ≤ y i ∧ y i ≤ y t) (dx : x o ≤ x t)
    {k h : ℤ} (pos : 0 < h) (lo : h ≤ 2*k-y o) (hi : h ≤ y t-2*k) (i j : Fin m) :
    h*(x j-x i-(x t-x o)) ≤ 2*(y t-y o) := by
  obtain ⟨a,cut⟩ := bands k ⟨o,by omega⟩ ⟨t,by omega⟩
  have h₁ := upper_cut range dx pos lo hi
    (u:=2*a+2) (fun i j l r => (cut i j l r).2) j
  have h₂ := upper_cut (x:=fun l => -x l) (y:=fun l => -y l) (o:=t) (t:=o)
    (fun l => ⟨neg_le_neg (range l).2,neg_le_neg (range l).1⟩) (neg_le_neg dx)
    (r:=-(2*k)) (u:=-(2*a)) pos (by dsimp; omega) (by dsimp; omega)
    (fun i j l r => by
      dsimp at *
      linarith only [(cut j i (by omega) (by omega)).1]) i
  linarith only [h₁,h₂]

theorem short_width (bands : Bands x y)
    (range : ∀ i, y o ≤ y i ∧ y i ≤ y t) {w : ℤ} (width : y t = y o + w)
    (dx : 0 ≤ 2*(x t-x o)) (half : 2*(x t-x o) ≤ w)
    (minimal : ∃ i j, w ≤ x j-x i) : w ≤ 10 := by
  by_contra! big
  obtain ⟨i,j,hij⟩ := minimal
  have := cut_bound bands range (by omega) (k:=(y o+6)/2) (h:=5) (by decide)
    (by omega) (by omega) i j
  omega

assert_kernel_only cut_bound
assert_kernel_only short_width
end Zakharov.Slice
