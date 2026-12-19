import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A necessary test for extending three partial splits on four atoms.
Only the displayed pairing and flag-sum laws are used. -/
namespace Graviterra.Quarter
noncomputable section

def entropy : ℝ := 2 - (3 * Real.log 3) / (4 * Real.log 2)

theorem entropy_strict : (4:ℝ)/5 < entropy := by
  have p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have k := Real.log_lt_log (show (0:ℝ) < 3^5 by norm_num)
    (show (3:ℝ)^5 < 2^8 by norm_num)
  rw [Real.log_pow, Real.log_pow] at k
  norm_num at k
  unfold entropy
  rw [lt_sub_comm, div_lt_iff₀ (by linarith : (0:ℝ) < 4 * Real.log 2)]
  linarith

structure Laws (F : Type*) where
  pair : F → F → ℝ
  join : F → F → F
  shrink : F → F
  super : ∀ z x y, pair z x + pair z y ≤ pair z (join x y)
  square : ∀ x y, pair (join x y) (join x y) =
    pair x x + pair y y + 2 * pair x y
  scale : ∀ z x, pair z (shrink x) = (2/5) * pair z x
  scalesq : ∀ x, pair (shrink x) (shrink x) = (4/25) * pair x x
  cauchy : ∀ x y, pair x y ^ 2 ≤ pair x x * pair y y

variable {F : Type*} (s : Laws F)

def triple (x y z : F) := s.join (s.join (s.join x y) (s.join x z)) (s.join y z)

lemma three_le (b x y z : F) :
    2 * (s.pair b x + s.pair b y + s.pair b z) ≤ s.pair b (triple s x y z) := by
  unfold triple
  linarith only [s.super b x y, s.super b x z, s.super b y z,
    s.super b (s.join x y) (s.join x z),
    s.super b (s.join (s.join x y) (s.join x z)) (s.join y z)]

/-- T is the full two-bit flag, nT its signed opposite, b the proposed
one-versus-three flag. x,y,z are the residual flags G_i plus nT. -/
structure Test (s : Laws F) (T nT b x y z : F) : Prop where
  full : s.pair T T = 2
  opposite : ∀ f, s.pair T f + s.pair nT f ≤ 0
  nx : s.pair nT x = 1/2
  ny : s.pair nT y = 1/2
  nz : s.pair nT z = 1/2
  bb : s.pair b b = entropy
  bt : s.pair b T = entropy
  bx : 0 ≤ s.pair b x
  byy : 0 ≤ s.pair b y
  bz : 0 ≤ s.pair b z

theorem necessary {T nT b x y z : F} (h : Test s T nT b x y z) :
    entropy ≤ (4/25) * s.pair (triple s x y z) (triple s x y z) - 2/5 := by
  let u := triple s x y z
  let v := s.join T (s.shrink u)
  have hl : 3 ≤ s.pair nT u := by
    change 3 ≤ s.pair nT (triple s x y z)
    linarith only [three_le s nT x y z,h.nx,h.ny,h.nz]
  have hb : 0 ≤ s.pair b u := by
    change 0 ≤ s.pair b (triple s x y z)
    linarith only [three_le s b x y z,h.bx,h.byy,h.bz]
  have low : entropy ≤ s.pair b v := by
    unfold v
    linarith only [s.super b T (s.shrink u), s.scale b u, h.bt,hb]
  have high : s.pair v v ≤ (4/25) * s.pair u u - 2/5 := by
    unfold v
    rw [s.square, h.full, s.scalesq, s.scale]
    linarith only [hl,h.opposite u]
  have cc := s.cauchy b v
  rw [h.bb] at cc
  have pos : 0 < entropy := by linarith [entropy_strict]
  have e : entropy ≤ s.pair v v := by
    apply (mul_le_mul_iff_right₀ pos).mp
    have le := mul_le_mul low low pos.le (pos.le.trans low)
    linarith only [le,cc]
  exact e.trans high

theorem strict_energy {T nT b x y z : F} (h : Test s T nT b x y z) :
    15/2 < s.pair (triple s x y z) (triple s x y z) := by
  linarith only [necessary s h, entropy_strict]

end
end Graviterra.Quarter
#print axioms Graviterra.Quarter.entropy_strict
#print axioms Graviterra.Quarter.necessary
#print axioms Graviterra.Quarter.strict_energy
