module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

/-!
# Sharp uncertainty between integer samples

Graviterra · Michael J Reale, Ph.D. and ChatGPT Astra (AI)

This is the analytic part of *Prediction and fractional degree in Gaussian
rank geometry*. An admissible gain curve is convex, monotone and
1-Lipschitz, vanishes through 1 and has the prescribed integer readings.
Its rate is defined here by the cut of its zero set.

The two visible shares in the family sum to 5/6. At its ends these are
(5/12, 5/12) and (6/12, 4/12). A single reading recovers the larger
share throughout the family. The assertion concerns real functions.
Realizations by operators and conjugacies are separate questions.
-/

namespace Graviterra.Prediction
noncomputable section
namespace Analytic
open Set

structure Profile (f : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ univ f
  mono : Monotone f
  bound : ∀ x y, x ≤ y → f y - f x ≤ y - x
  vanish : ∀ x, x ≤ 1 → f x = 0

variable {f : ℝ → ℝ}

theorem Profile.nonnegative (h : Profile f) (x : ℝ) : 0 ≤ f x := by
  rcases le_total x 1 with e|e
  · exact (h.vanish _ e).ge
  exact (h.vanish _ le_rfl).symm.trans_le (h.mono e)

theorem Profile.after (h : Profile f) (m x : ℝ) (le : x ≤ m) :
    f m - f x ≤ (f (m+1)-f m) * (m-x) := by
  rcases le.eq_or_lt with rfl|lt
  · rw [sub_self,sub_self,mul_zero]
  have e := h.convex.slope_mono_adjacent (mem_univ x) (mem_univ (m+1)) lt (lt_add_one m)
  rw [add_sub_cancel_left,div_one] at e
  exact (div_le_iff₀ (sub_pos.mpr lt)).mp e

def low (q : ℝ) := max (q*(5/6)-2) 0

def high (q : ℝ) := max (q*(1/2)-1) 0 + max (q*(1/3)-1) 0

def grid (n : ℕ) : ℝ := low ((n:ℝ)+1)

variable {q a : ℝ}

theorem low_eq (h : 3 ≤ q) : low q = q*(5/6)-2 :=
  max_eq_left (by linarith only [h])

theorem high_eq (h : 3 ≤ q) : high q = q*(5/6)-2 := by
  rw [high,max_eq_left (by linarith only [h] : 0 ≤ q*(1/2)-1),
    max_eq_left (by linarith only [h] : 0 ≤ q*(1/3)-1)]
  ring

theorem three (p : Profile f) (two : f 2 = 0) (mid : f 3 = 1/2) (four : f 4 = 4/3)
    (le : q ≤ 3) : low q ≤ f q ∧ f q ≤ high q := by
  have h := p.after 3 q le
  rw [show (3:ℝ)+1=4 by norm_num,mid,four] at h
  refine ⟨max_le (by linarith only [h]) (p.nonnegative q),?_⟩
  rw [high]
  apply le_add_of_le_of_nonneg _ (le_max_right _ _)
  rcases le_total q 2 with b|b
  · exact (p.mono b).trans (two.trans_le (le_max_right _ _))
  have t := p.convex.2 (Set.mem_univ (2:ℝ)) (Set.mem_univ (3:ℝ)) (sub_nonneg.mpr le)
    (sub_nonneg.mpr b) (by ring)
  simp only [smul_eq_mul,two,mid,show (3-q)*2+(q-2)*3=q by ring] at t
  exact le_max_of_le_left (by linarith only [t])

theorem rate (p : Profile f) (two : f 2 = 0) (mid : f 3 = 1/2) (four : f 4 = 4/3)
    (cut : ∀ x, f x = 0 ↔ x*a ≤ 1) : a ∈ Set.Icc (5/12:ℝ) (1/2) := by
  refine ⟨?_,by linarith only [(cut 2).mp two]⟩
  by_contra! ha
  have pos : 0 < a := by
    by_contra! b
    have e := (cut 3).mpr (by linarith only [b])
    linarith only [mid,e]
  have lim : 1/a ≤ (3:ℝ) := by
    rw [div_le_iff₀ pos]
    by_contra! b
    have e := (cut 3).mpr b.le
    linarith only [mid,e]
  have t := (three p two mid four lim).1
  rw [(cut _).mpr (by rw [div_mul_cancel₀ _ pos.ne']),low] at t
  have c : 12/5 < (1:ℝ)/a := (lt_div_iff₀ pos).mpr (by linarith only [ha])
  linarith only [(le_max_left _ _).trans t,c]

theorem tail (p : Profile f) (sample : ∀ n : ℕ, f ((n:ℝ)+1) = grid n) (le : 3 ≤ q) :
    f q = q*(5/6)-2 := by
  let n := ⌊q-1⌋₊
  let m : ℝ := (n:ℝ)+1
  have l : m ≤ q := by
    have b : (n:ℝ) ≤ q-1 := Nat.floor_le (by linarith only [le])
    unfold m
    linarith only [b]
  have h : q ≤ m+1 := by
    have b : q-1 < (n:ℝ)+1 := Nat.lt_floor_add_one _
    unfold m
    linarith only [b]
  have b : 3 ≤ m := by
    have a : (2:ℕ) ≤ n := Nat.le_floor (by push_cast; linarith only [le])
    have c : (2:ℝ) ≤ n := by exact_mod_cast a
    unfold m
    linarith only [c]
  have h₀ : f m = m*(5/6)-2 := (sample n).trans (low_eq b)
  have h₁ : f (m+1) = (m+1)*(5/6)-2 := by
    simpa only [Nat.cast_succ,m] using (sample (n+1)).trans (low_eq (by
      rw [Nat.cast_succ]; unfold m at b; linarith only [b]))
  have h₂ : f (m+1+1) = (m+1+1)*(5/6)-2 := by
    simpa only [Nat.cast_succ,m] using (sample (n+1+1)).trans (low_eq (by
      rw [Nat.cast_succ,Nat.cast_succ]; unfold m at b; linarith only [b]))
  have t := p.convex.2 (Set.mem_univ m) (Set.mem_univ (m+1))
    (sub_nonneg.mpr h) (sub_nonneg.mpr l) (by ring)
  simp only [smul_eq_mul,show (m+1-q)*m+(q-m)*(m+1)=q by ring,h₀,h₁] at t
  have r := p.after (m+1) q h
  rw [h₁,h₂] at r
  linarith only [r,t]

theorem widest (x : ℝ) :
    high x - low x ≤ 1/5 ∧ (high x - low x = 1/5 ↔ x = 12/5) := by
  rcases le_total 3 x with h|h
  · rw [high_eq h,low_eq h]
    constructor
    · linarith only
    constructor <;> intro e <;> linarith only [e,h]
  rw [high,max_eq_right (by linarith only [h] : x*(1/3)-1 ≤ 0),add_zero,low]
  rcases le_total x 2 with l|l
  · rw [max_eq_right (by linarith only [l] : x*(1/2)-1 ≤ 0),
      max_eq_right (by linarith only [l] : x*(5/6)-2 ≤ 0)]
    constructor
    · linarith only
    constructor <;> intro e <;> linarith only [e,l]
  rw [max_eq_left (by linarith only [l] : 0 ≤ x*(1/2)-1)]
  rcases le_total x (12/5) with b|b
  · rw [max_eq_right (by linarith only [b] : x*(5/6)-2 ≤ 0)]
    constructor
    · linarith only [b]
    constructor <;> intro e <;> linarith only [e]
  rw [max_eq_left (by linarith only [b] : 0 ≤ x*(5/6)-2)]
  constructor
  · linarith only [b]
  constructor <;> intro e <;> linarith only [e]

variable {y : ℝ}

def rangeA := Icc (5/12:ℝ) (1/2)

def family (a q : ℝ) := max (q*a-1) 0 + max (q*(5/6-a)-1) 0

theorem left : family (5/12) = low := by
  funext q
  rw [family,show (5:ℝ)/6-5/12=5/12 by norm_num,low]
  rcases le_total (q*(5/12)-1) 0 with h|h
  · rw [max_eq_right h,max_eq_right (by linarith only [h] : q*(5/6)-2 ≤ 0),add_zero]
  rw [max_eq_left h,max_eq_left (by linarith only [h] : 0 ≤ q*(5/6)-2)]
  ring

theorem right : family (1/2) = high := by
  funext q
  rw [family,show (5:ℝ)/6-1/2 = 1/3 by norm_num,high]

theorem early (h : a ∈ rangeA) (le : q ≤ 2) : family a q = 0 := by
  have x := mul_le_mul_of_nonneg_right le (show 0 ≤ a by linarith only [h.1])
  have y' := mul_le_mul_of_nonneg_right le (show 0 ≤ 5/6-a by linarith only [h.2])
  rw [family,max_eq_right (by linarith only [h.2,x] : q*a-1 ≤ 0),
    max_eq_right (by linarith only [h.1,y'] : q*(5/6-a)-1 ≤ 0),add_zero]

theorem late (h : a ∈ rangeA) (le : 3 ≤ q) : family a q = low q := by
  have x := mul_le_mul_of_nonneg_right le (show 0 ≤ a by linarith only [h.1])
  have y' := mul_le_mul_of_nonneg_right le (show 0 ≤ 5/6-a by linarith only [h.2])
  rw [family,max_eq_left (by linarith only [h.1,x] : 0 ≤ q*a-1),
    max_eq_left (by linarith only [h.2,y'] : 0 ≤ q*(5/6-a)-1),low_eq le]
  ring

theorem integer (h : a ∈ rangeA) (n : ℕ) : family a ((n:ℝ)+1) = grid n := by
  rcases le_or_gt n 1 with b|b
  · have e : (n:ℝ) ≤ 1 := by exact_mod_cast b
    have t : (n:ℝ)+1 ≤ 2 := by linarith only [e]
    rw [early h t,grid,← left,early (by norm_num [rangeA]) t]
  have e : 2 ≤ (n:ℝ) := by exact_mod_cast (show 2 ≤ n from b)
  exact late h (by linarith only [e])

theorem through (lo : low q ≤ y) (hi : y ≤ high q) :
    ∃ a ∈ rangeA, family a q = y := by
  rcases le_or_gt q 2 with b|b
  · have l : low q = 0 := by rw [← left,early (by norm_num [rangeA]) b]
    have h : high q = 0 := by rw [← right,early (by norm_num [rangeA]) b]
    exact ⟨5/12,by norm_num [rangeA],by rw [left]; linarith only [l,h,lo,hi]⟩
  rcases le_or_gt 3 q with c|c
  · exact ⟨5/12,by norm_num [rangeA],by rw [left]; linarith only [low_eq c,high_eq c,lo,hi]⟩
  rw [high,max_eq_right (by linarith only [c] : q*(1/3)-1 ≤ 0),add_zero,
    max_eq_left (by linarith only [b] : 0 ≤ q*(1/2)-1)] at hi
  have p : 0 < q := by linarith only [b]
  have l := (le_max_left _ _).trans lo
  have z := (le_max_right _ _).trans lo
  refine ⟨(y+1)/q,⟨(le_div_iff₀ p).mpr (by linarith only [l,z]),
    (div_le_iff₀ p).mpr (by linarith only [hi])⟩,?_⟩
  rw [family,mul_sub,mul_div_cancel₀ _ p.ne',add_sub_cancel_right,max_eq_left z,
    max_eq_right (by linarith only [l] : q*(5/6)-(y+1)-1 ≤ 0),add_zero]

/-- All five analytic constraints, including every positive integer reading. -/
def Fits (f : ℝ → ℝ) : Prop :=
  ConvexOn ℝ univ f ∧ Monotone f ∧
  (∀ x y, x ≤ y → f y - f x ≤ y - x) ∧
  (∀ x, x ≤ 1 → f x = 0) ∧
  (∀ n : ℕ, f ((n : ℝ) + 1) = grid n)

theorem Fits.profile (h : Fits f) : Profile f :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem Fits.samples (h : Fits f) : f 2 = 0 ∧ f 3 = 1/2 ∧ f 4 = 4/3 := by
  have h₂ := h.2.2.2.2 1
  have h₃ := h.2.2.2.2 2
  have h₄ := h.2.2.2.2 3
  norm_num [grid, low] at h₂ h₃ h₄
  exact ⟨h₂, h₃, h₄⟩

theorem Fits.band (h : Fits f) (x : ℝ) : f x ∈ Icc (low x) (high x) := by
  obtain ⟨h₂, h₃, h₄⟩ := h.samples
  rcases le_total x 3 with hx|hx
  · exact three h.profile h₂ h₃ h₄ hx
  rw [low_eq hx, high_eq hx, tail h.profile h.2.2.2.2 hx]
  exact ⟨le_rfl, le_rfl⟩

/-- The positive part of an affine function is convex. -/
theorem hinge_convex (c : ℝ) : ConvexOn ℝ univ (fun x : ℝ => max (x*c-1) 0) := by
  have h : ConvexOn ℝ univ (fun x : ℝ => x*c-1) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ u v _ _ huv
    simp only [smul_eq_mul]
    linarith only [huv]
  exact h.sup (convexOn_const 0 convex_univ)

theorem hinge_bound (x y c : ℝ) (h : x ≤ y) (hc : 0 ≤ c) :
    max (y*c-1) 0 - max (x*c-1) 0 ≤ (y-x)*c := by
  apply (max_sub_max_le_max _ _ _ _).trans
  apply max_le
  · exact le_of_eq (by ring)
  rw [sub_self]
  exact mul_nonneg (sub_nonneg.mpr h) hc

theorem family_fits (h : a ∈ rangeA) : Fits (family a) := by
  have ha : 0 ≤ a := by linarith only [h.1]
  have hb : 0 ≤ 5/6-a := by linarith only [h.2]
  refine ⟨(hinge_convex a).add (hinge_convex (5/6-a)), ?_, ?_, ?_, integer h⟩
  · intro x y e
    exact add_le_add (max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_right e ha) 1) le_rfl)
      (max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_right e hb) 1) le_rfl)
  · intro x y e
    unfold family
    linarith only [hinge_bound x y _ e ha, hinge_bound x y _ e hb, e]
  · intro x e
    exact early h (by linarith only [e])

theorem family_cut (h : a ∈ rangeA) (x : ℝ) : family a x = 0 ↔ x*a ≤ 1 := by
  unfold family
  constructor
  · intro e
    linarith only [e, le_max_left (x*a-1) 0, le_max_right (x*(5/6-a)-1) 0]
  intro e
  have b : x*(5/6-a) ≤ 1 := by
    rcases le_total x 0 with hx|hx
    · exact (mul_nonpos_of_nonpos_of_nonneg hx (by linarith only [h.2])).trans zero_le_one
    exact (mul_le_mul_of_nonneg_left (by linarith only [h.1] : 5/6-a ≤ a) hx).trans e
  rw [max_eq_right (sub_nonpos.mpr e), max_eq_right (sub_nonpos.mpr b), add_zero]

theorem calibrate (h : a ∈ rangeA) :
    a = (5/12) * (1 + family a (12/5)) := by
  rw [family, max_eq_left (by linarith only [h.1] : 0 ≤ 12/5*a-1),
    max_eq_right (by linarith only [h.1] : 12/5*(5/6-a)-1 ≤ 0)]
  ring

end Analytic
end

open Analytic

theorem sharp_band :
    let fits (f : ℝ → ℝ) := ConvexOn ℝ Set.univ f ∧ Monotone f ∧
      (∀ x y : ℝ, x ≤ y → f y - f x ≤ y - x) ∧
      (∀ x : ℝ, x ≤ 1 → f x = 0) ∧
      (∀ n : ℕ, f ((n : ℝ) + 1) = max (((n : ℝ) + 1) * (5/6) - 2) 0)
    let cut (f : ℝ → ℝ) (a : ℝ) := ∀ x, f x = 0 ↔ x * a ≤ 1
    let shares := Set.Icc (5/12 : ℝ) (1/2)
    let gain (a x : ℝ) := max (x * a - 1) 0 + max (x * (5/6 - a) - 1) 0
    let lower (x : ℝ) := max (x * (5/6) - 2) 0
    let upper (x : ℝ) := max (x * (1/2) - 1) 0 + max (x * (1/3) - 1) 0
    gain (5/12) = lower ∧ gain (1/2) = upper ∧
    (∀ a ∈ shares, fits (gain a) ∧ cut (gain a) a ∧
      a = (5/12) * (1 + gain a (12/5))) ∧
    (∀ a : ℝ, (∃ f, fits f ∧ cut f a) ↔ a ∈ shares) ∧
    (∀ x y : ℝ, (∃ f, fits f ∧ f x = y) ↔ y ∈ Set.Icc (lower x) (upper x)) ∧
    (∀ x y : ℝ, (∃ a ∈ shares, gain a x = y) ↔ y ∈ Set.Icc (lower x) (upper x)) ∧
    lower (12/5) = 0 ∧ upper (12/5) = 1/5 ∧
    (∀ x : ℝ, upper x - lower x ≤ 1/5 ∧ (upper x - lower x = 1/5 ↔ x = 12/5)) := by
  intro fits cut shares gain lower upper
  refine ⟨left, right, ?_, ?_, ?_, ?_, ?_, ?_, widest⟩
  · exact fun _ ha => ⟨family_fits ha, family_cut ha, calibrate ha⟩
  · intro a
    constructor
    · rintro ⟨f, hf, hc⟩
      change Fits f at hf
      obtain ⟨h₂, h₃, h₄⟩ := hf.samples
      exact rate hf.profile h₂ h₃ h₄ hc
    exact fun ha => ⟨family a, family_fits ha, family_cut ha⟩
  · intro x y
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact Fits.band hf x
    intro hy
    obtain ⟨a, ha, e⟩ := through hy.1 hy.2
    exact ⟨family a, family_fits ha, e⟩
  · intro x y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (family_fits ha).band x
    exact fun hy => through hy.1 hy.2
  · norm_num [lower]
  · norm_num [upper]

end Graviterra.Prediction
