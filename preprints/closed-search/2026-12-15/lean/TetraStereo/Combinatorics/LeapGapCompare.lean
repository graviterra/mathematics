import TetraStereo.Combinatorics.LeapGapBudget
import Mathlib.Tactic.LinearCombination

/-! # A common interval of constant truth for every radical test

The argument uses no genericity condition. Every sign includes its
zero case. Square roots of zero cover tangent plane intersections.
-/
namespace TetraStereo.Combinatorics.Gap
noncomputable section

def budget (L : ℝ) : ℝ := 4096*L^16

theorem budget_ge {L : ℝ} (hl : 1 ≤ L) : 1 ≤ budget L :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hl)

structure Inside (L r t : ℝ) : Prop where
  base : 1 ≤ L
  rpos : 0 < r
  rsmall : r < 1/budget L
  tpos : 0 < t
  tsmall : t < 1/budget L

namespace Inside
variable {L r t : ℝ} (i : Inside L r t)
include i

theorem grade {c n : ℕ} {f : Fn} (h : Grade L c n f) (hc : c ≤ 4096) (hn : n ≤ 16) :
    Same (f r) (f t) := by
  have u : Mass f (budget L) := by
    unfold budget
    simpa only [Grade,Nat.cast_ofNat] using h.up i.base hc hn
  exact u.same (budget_ge i.base) le_rfl i.rpos i.rsmall i.tpos i.tsmall

theorem first {f : Fn} (h : Mass f L) : Same (f r) (f t) :=
  i.grade (Grade.first h) (by decide) (by decide)

/-- A pole test also allows a constant term and a signed radical. -/
theorem pole {a b T : Fn} (ha : Mass a L) (hb : Mass b L) (hT : Mass T L)
    (hr : 0 ≤ T r) (ht : 0 ≤ T t) :
    Same (a r + b r*√(T r)) (a t + b t*√(T t)) := by
  apply Same.quadratic hr ht (i.first hT) (i.first ha) (i.first hb)
  exact i.grade (((Grade.first ha).sq.raise i.base 3 (by decide)).sub
    ((Grade.first hb).sq.mul (Grade.first hT))) (by decide) (by decide)

end Inside

namespace Test
variable (s : Test)

/-- The pair of plane offsets and the tested row must have real roots. -/
def Valid (t : ℝ) := 0 ≤ s.A t ∧ 0 ≤ s.B t ∧ 0 ≤ s.T t
def rad (t : ℝ) := s.E t + s.F t * √(s.W t)
def alpha (t : ℝ) := s.a t*√(s.A t) + s.b t*√(s.B t)
def gamma (t : ℝ) := s.d t*√(s.T t)
def mid (t : ℝ) := s.x t + s.y t*√(s.W t)
def result (t : ℝ) := s.alpha t + s.gamma t + s.c t * √(s.rad t)
def Hit (t : ℝ) := s.Valid t ∧ 0 ≤ s.rad t
def Pass (t : ℝ) := s.Hit t ∧ 0 ≤ s.result t

variable {s : Test} {t : ℝ}

theorem Valid.prod (h : s.Valid t) : 0 ≤ s.W t := mul_nonneg h.1 h.2.1

theorem alpha_sq (h : s.Valid t) : s.alpha t ^ 2 = s.u t + s.v t*√(s.W t) := by
  rw [alpha,add_sq,mul_pow,mul_pow,Real.sq_sqrt h.1,Real.sq_sqrt h.2.1,
    u,v,W,Real.sqrt_mul h.1]
  ring

theorem gamma_sq (h : s.Valid t) : s.gamma t ^ 2 = s.g t := by
  rw [gamma,mul_pow,Real.sq_sqrt h.2.2,g]

theorem mid_diff (h : s.Valid t) :
    s.mid t ^ 2 - (2*s.alpha t*s.gamma t)^2 = s.p t + s.q t*√(s.W t) := by
  rw [mid,add_sq,mul_pow,mul_pow,mul_pow,Real.sq_sqrt h.prod,alpha_sq h,gamma_sq h,p,q]
  ring

theorem last_diff (h : s.Valid t) (hp : 0 ≤ s.rad t) :
    (s.alpha t + s.gamma t)^2 - (s.c t*√(s.rad t))^2 =
      s.mid t + 2*s.alpha t*s.gamma t := by
  rw [add_sq,mul_pow,Real.sq_sqrt hp,alpha_sq h,gamma_sq h,mid,x,y,rad]
  ring

namespace Small
variable {L r : ℝ} (h : s.Small L) (i : Inside L r t)
include h i

theorem valid_iff : s.Valid r ↔ s.Valid t :=
  and_congr (i.first h.A).nonneg (and_congr (i.first h.B).nonneg (i.first h.T).nonneg)

private theorem quad {P Q : Fn} (hr : s.Valid r) (ht : s.Valid t)
    (hp : Same (P r) (P t)) (hq : Same (Q r) (Q t))
    (hd : Same (s.disc P Q r) (s.disc P Q t)) :
    Same (P r + Q r*√(s.W r)) (P t + Q t*√(s.W t)) :=
  Same.quadratic hr.prod ht.prod (i.grade h.W (by decide) (by decide)) hp hq hd

theorem rad_same (hr : s.Valid r) (ht : s.Valid t) : Same (s.rad r) (s.rad t) :=
  h.quad i hr ht (i.first h.E) (i.first h.F)
    (i.grade h.disc_EF (by decide) (by decide))

theorem alpha_same (hr : s.Valid r) (ht : s.Valid t) : Same (s.alpha r) (s.alpha t) := by
  apply ((i.first h.a).mul (i.first h.A).root).add ((i.first h.b).mul (i.first h.B).root)
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hr.1,Real.sq_sqrt hr.2.1,
    Real.sq_sqrt ht.1,Real.sq_sqrt ht.2.1]
  exact i.grade h.disc_ab (by decide) (by decide)

theorem sum_same (hr : s.Valid r) (ht : s.Valid t) :
    Same (s.alpha r + s.gamma r) (s.alpha t + s.gamma t) := by
  apply (h.alpha_same i hr ht).add ((i.first h.d).mul (i.first h.T).root)
  change Same (s.alpha r ^ 2 - s.gamma r ^ 2) (s.alpha t ^ 2 - s.gamma t ^ 2)
  rw [alpha_sq hr,alpha_sq ht,gamma_sq hr,gamma_sq ht,add_sub_right_comm,
    add_sub_right_comm (s.u t)]
  exact h.quad (P := fun y => s.u y-s.g y) i hr ht
    (i.grade (h.u.sub h.g) (by decide) (by decide))
    (i.grade h.v (by decide) (by decide)) (i.grade h.disc_ugv (by decide) (by decide))

theorem middle (hr : s.Valid r) (ht : s.Valid t) :
    Same (s.mid r + 2*s.alpha r*s.gamma r) (s.mid t + 2*s.alpha t*s.gamma t) := by
  have mid' : Same (s.mid r) (s.mid t) := h.quad i hr ht
    (i.grade h.x (by decide) (by decide)) (i.grade h.y (by decide) (by decide))
    (i.grade h.disc_xy (by decide) (by decide))
  have g' : Same (s.gamma r) (s.gamma t) := (i.first h.d).mul (i.first h.T).root
  apply mid'.add (((Same.refl 2).mul (h.alpha_same i hr ht)).mul g')
  rw [mid_diff hr,mid_diff ht]
  exact h.quad i hr ht (i.grade h.p (by decide) (by decide))
    (i.grade h.q (by decide) (by decide)) (i.grade h.disc_pq (by decide) (by decide))

theorem hit_iff : s.Hit r ↔ s.Hit t := by
  constructor
  · intro hr
    have ht := (h.valid_iff i).mp hr.1
    exact ⟨ht,(h.rad_same i hr.1 ht).nonneg.mp hr.2⟩
  intro ht
  have hr := (h.valid_iff i).mpr ht.1
  exact ⟨hr,(h.rad_same i hr ht.1).nonneg.mpr ht.2⟩

theorem result_same (hr : s.Hit r) : Same (s.result r) (s.result t) := by
  have ht := (h.hit_iff i).mp hr
  apply (h.sum_same i hr.1 ht.1).add ((i.first h.c).mul (h.rad_same i hr.1 ht.1).root)
  rw [last_diff hr.1 hr.2,last_diff ht.1 ht.2]
  exact h.middle i hr.1 ht.1

theorem pass_iff : s.Pass r ↔ s.Pass t := by
  constructor
  · exact fun hr => ⟨(h.hit_iff i).mp hr.1,(h.result_same i hr.1).nonneg.mp hr.2⟩
  intro ht
  have hr := (h.hit_iff i).mpr ht.1
  exact ⟨hr,(h.result_same i hr).nonneg.mpr ht.2⟩

end Small
end Test
assert_kernel_only Inside.pole
assert_kernel_only Test.Small.rad_same
assert_kernel_only Test.Small.result_same
assert_kernel_only Test.Small.pass_iff
end
end TetraStereo.Combinatorics.Gap
