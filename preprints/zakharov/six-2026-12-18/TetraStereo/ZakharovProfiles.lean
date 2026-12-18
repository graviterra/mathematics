import TetraStereo.KernelOnly
import Mathlib.Data.Nat.Basic

/-!
# Arithmetic of the rank-five projection charts

The prismatic relation implies a sharp three-level line rule without using
parallelism. The shared diagonals of chart three form two complete graphs.
The estimate on each complete graph uses four inputs of size five.
-/

namespace Zakharov

/-- Three corner levels and the three opposite pairs in a prism. -/
structure Prism where
  a : ℕ
  b : ℕ
  c : ℕ
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ
  r : ℕ
  s : ℕ
  ab : x + y = a + b
  bc : u + v = b + c
  ac : r + s = a + c

def Prism.sum (t : Prism) : ℕ := t.a+t.b+t.c+t.x+t.y+t.u+t.v+t.r+t.s

theorem Prism.three (t : Prism) : t.sum = 3*(t.a+t.b+t.c) := by
  have := t.ab
  have := t.ac
  have := t.bc
  unfold Prism.sum
  omega

/-- Odd levels coincide with middle levels on a three-level line. -/
def Prism.oddCount (t : Prism) : ℕ :=
  t.a%2+t.b%2+t.c%2+t.x%2+t.y%2+t.u%2+t.v%2+t.r%2+t.s%2

theorem Prism.no_single_odd (t : Prism) : t.oddCount ≠ 1 := by
  have h₁ := t.ab
  have h₂ := t.ac
  have h₃ := t.bc
  have hh (x y a b : ℕ) (h : x+y=a+b) :
      (x%2+y%2=1 ↔ a%2+b%2=1) := by omega
  have := hh _ _ _ _ h₁
  have := hh _ _ _ _ h₂
  have := hh _ _ _ _ h₃
  unfold Prism.oddCount
  omega

def Short (x y z : ℕ) : Prop :=
  x + y + z ≤ 8 ∨
    (x = 1 ∧ y = 4 ∧ z = 4) ∨
    (x = 3 ∧ y = 3 ∧ z = 3) ∨
    (x = 4 ∧ y = 4 ∧ z = 1)

theorem three_level {x y z : ℕ} (hx : x ≤ 4) (hy : y ≤ 4) (hz : z ≤ 4)
    (h : x+y+z ≤ 9)
    (hp : x+y+z = 9 → ∃ t : Prism, t.sum = y+2*z ∧ t.oddCount = y) :
    Short x y z := by
  by_cases he : x+y+z = 9
  · obtain ⟨t,h₁,h₂⟩ := hp he
    clear hp
    have := t.three
    have := t.no_single_odd
    unfold Short
    have cases : z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 := by omega
    rcases cases with h|h|h|h|h <;> omega
  · exact Or.inl (by omega)

private def maxMid (a b : ℕ) : ℕ :=
  if (a=1 ∧ b=4) ∨ (a=4 ∧ b=1) then 4
  else if a=3 ∧ b=3 then 3
  else min 4 (8-a-b)

private theorem mid_bound {x y z : ℕ} (hy : y ≤ 4) (h : Short x y z) :
    y ≤ maxMid x z := by
  unfold Short at h
  unfold maxMid
  split
  · exact hy
  · split <;> omega

set_option maxHeartbeats 1000000 in
private theorem four_corners : ∀ a b c d : Fin 5,
    2 * (a.val+b.val+c.val+d.val) +
      maxMid a b + maxMid a c + maxMid a d +
      maxMid b c + maxMid b d + maxMid c d ≤ 42 := by
  decide +kernel

structure DiagonalCenters where
  ab : Fin 5
  ac : Fin 5
  ad : Fin 5
  bc : Fin 5
  bd : Fin 5
  cd : Fin 5

def DiagonalCenters.sum (f : DiagonalCenters) :=
  f.ab.val+f.ac.val+f.ad.val+f.bc.val+f.bd.val+f.cd.val

structure CornerBlock (f : DiagonalCenters) where
  a : Fin 5
  b : Fin 5
  c : Fin 5
  d : Fin 5
  ab : Short a f.ab b
  ac : Short a f.ac c
  ad : Short a f.ad d
  bc : Short b f.bc c
  bd : Short b f.bd d
  cd : Short c f.cd d

def CornerBlock.sum {f : DiagonalCenters} (t : CornerBlock f) :=
  t.a.val+t.b.val+t.c.val+t.d.val

theorem corner_bound {f : DiagonalCenters} (t : CornerBlock f) :
    2 * t.sum + f.sum ≤ 42 := by
  have := four_corners t.a t.b t.c t.d
  have := mid_bound (Nat.le_of_lt_succ f.ab.isLt) t.ab
  have := mid_bound (Nat.le_of_lt_succ f.ac.isLt) t.ac
  have := mid_bound (Nat.le_of_lt_succ f.ad.isLt) t.ad
  have := mid_bound (Nat.le_of_lt_succ f.bc.isLt) t.bc
  have := mid_bound (Nat.le_of_lt_succ f.bd.isLt) t.bd
  have := mid_bound (Nat.le_of_lt_succ f.cd.isLt) t.cd
  unfold CornerBlock.sum DiagonalCenters.sum
  omega

theorem chart_three {f g : DiagonalCenters} (t : CornerBlock f) (u : CornerBlock g)
    (shared : f.sum = g.sum) : t.sum+u.sum+f.sum ≤ 42 := by
  have := corner_bound t
  have := corner_bound u
  omega

theorem small_triangle {a b c u v w : ℕ}
    (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4)
    (hu : u ≤ 4) (hv : v ≤ 4) (hw : w ≤ 4)
    (hai : Short b u c) (hbi : Short a v c) (hci : Short a w b) :
    a+b+c+u+v+w ≤ 18 ∧
    (a+b+c+u+v+w = 18 → 0<a ∧ 0<b ∧ 0<c ∧ 0<u ∧ 0<v ∧ 0<w) := by
  unfold Short at *
  omega

/-- Any small side with a nonsaturated midpoint must be the exceptional
5–8–5 side. No ordering assumptions on the corners are required. -/
theorem large_triangle {a b c u v w n : ℕ}
    (ha : a ≤ 9) (hb : b ≤ 9) (hc : c ≤ 9)
    (hu : u ≤ 9) (hv : v ≤ 9) (hw : w ≤ 9)
    (hna : 2*(b+c+u) < n) (hnb : 2*(a+c+v) < n) (hnc : 2*(a+b+w) < n)
    (h : a+b+c+u+v+w = n) (hn : 43 ≤ n) :
    0 < a ∧ 0 < u ∧ (19 ≤ b+c+u ∨ u=9 ∨
      (n=43 ∧ a=7 ∧ b=5 ∧ c=5 ∧ u=8 ∧ v=9 ∧ w=9)) := by
  omega

theorem chart_ten {n bottom middle apex : ℕ}
    (hn : 43 ≤ n) (hsum : bottom+middle+apex=n)
    (hb : 2*bottom < n) (hm : middle ≤ 18) (ht : apex ≤ 4) :
    n=43 ∧ bottom=21 ∧ middle=18 ∧ apex=4 := by omega

theorem shear {x y z : ℕ} (hin : x+y+2*z≤4) (hmiss : 1≤x+z) :
    x+z-1 + y + z ≤ 3 ∧ x+z-1+1 = x+z := by omega

/-- With the integer height over the center normalized to [0,1], twice
the middle lies between sums of outer endpoints. This forces two exact
one-step layers. The same statement works for arbitrary integral centers. -/
theorem centered_intervals {a b c d e f : Int}
    (hl : a+1≤b) (hm : c+1≤d) (hr : e+1≤f)
    (hsmall : d≤c+1) (hlo : 2*c ≤ a+e) (hhi : b+f ≤ 2*d) :
    a+e=2*c ∧ b+f=2*d ∧ b=a+1 ∧ d=c+1 ∧ f=e+1 := by omega

theorem no_centered_nine {a b c d e f : Int} {l u : ℕ}
    (hl : a+1≤b) (hm : c+1≤d) (hr : e+1≤f)
    (hsmall : d≤c+1) (hlo : 2*c ≤ a+e) (hhi : b+f ≤ 2*d)
    (cover : l+u=9) (low : a+e=2*c → l ≤ 4) (high : b+f=2*d → u ≤ 4) :
    False := by
  obtain ⟨lo,hi,_⟩ := centered_intervals hl hm hr hsmall hlo hhi
  have := low lo
  have := high hi
  omega

assert_kernel_only Zakharov.three_level
assert_kernel_only Zakharov.chart_three
assert_kernel_only Zakharov.small_triangle
assert_kernel_only Zakharov.large_triangle
assert_kernel_only Zakharov.chart_ten
assert_kernel_only Zakharov.no_centered_nine

end Zakharov
