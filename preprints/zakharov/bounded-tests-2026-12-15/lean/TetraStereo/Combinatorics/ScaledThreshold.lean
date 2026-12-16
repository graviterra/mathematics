import TetraStereo.Combinatorics.ThresholdNumbers

/-!
# Degree and log-norm bounds for elimination with one exceptional column

The matrix construction, transfer and geometry are separate written arguments.
Here we prove the degree identity, numerical recurrence, and final comparison.
-/
namespace Zakharov.ScaledThreshold

def b (j : ℕ) := 7 * 2^j
def D (j : ℕ) := 2^(b j)
def e (j : ℕ) := 2^(15+2*j)
def a (j : ℕ) := 2^(17+2*j)
def g (j : ℕ) := 2^(36+4*j)

/-- Twice the degree estimate before dividing the triangular numbers by two. -/
theorem small_minor (d l : ℕ) :
    2*((d+l+1)*d) + d*(d-1) + l*(l+1) =
    (d+l)*(d+l+1) + 2*d^2 := by
  cases d <;> simp only [Nat.succ_sub_one, Nat.zero_mul] <;> ring

theorem start :
    9*11 ≤ 126 ∧ 127 ≤ D 0 ∧ 126+127*5*5185 ≤ e 0 * D 0 ∧
    2^24 ≤ a 0 * D 0 ∧ 2^41 ≤ g 0 * D 0 := by decide +kernel

theorem growth (j : ℕ) :
    D (j+1) = D j ^ 2 ∧ e (j+1) = 4*e j ∧ a (j+1) = 4*a j ∧
    g (j+1) = 16*g j ∧ g j = 16*e j*a j := by
  unfold D b e a g
  simp only [pow_succ, Nat.mul_add, pow_add, pow_mul]
  ring_nf
  simp only [Nat.mul_comm j 2, pow_mul, show (4:ℕ)^2 = 16 by decide, and_self, eq_self]

theorem scale {j : ℕ} (hj : j ≤ 6) :
    128*b j ≤ a j ∧ 1+15+2*j+b j ≤ a j ∧ 2 ≤ e j ∧ 2 ≤ D j := by
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem step {j : ℕ} (hj : j ≤ 6) :
    (D j)^2 = D (j+1) ∧
    4*a j*D j^2 ≤ a (j+1)*D (j+1) ∧
    2*e j*D j^2+(e j+2)*D j ≤ e (j+1)*D (j+1) ∧
    4*e j*a j*D j^2+3*g j*D j ≤ g (j+1)*D (j+1) := by
  obtain ⟨hd,he,ha,hg,hr⟩ := growth j
  obtain ⟨_,_,he2,hd2⟩ := scale hj
  rw [hd,he,ha,hg,hr]
  have hl : D j ≤ D j ^ 2 := by nlinarith
  refine ⟨rfl,le_rfl,?_,?_⟩
  · have hu := Nat.mul_le_mul (show e j+2 ≤ 2*e j by omega) hl
    nlinarith
  · have hu := Nat.mul_le_mul_left (e j*a j) hl
    nlinarith [Nat.zero_le (e j*a j*(D j)^2)]

def Regime (j m A : ℕ) : Prop :=
  (j+m ≤ 6 ∧ A = 512) ∨ (j+m ≤ 4 ∧ A = 165) ∨ (j+m ≤ 3 ∧ A = 105) ∨
  (j+m ≤ 2 ∧ A = 73)

theorem stops {j m A : ℕ} (h : Regime j m A) :
    36+4*j+b j < A ∧
    (1 ≤ m → 12+(17+2*j)+(m+1)*b j < A ∧ 3+(36+4*j)+2*b j < A) ∧
    20*(15+2*j+b j) < 2^14 ∧ 14 < A := by
  unfold Regime at h
  have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold b <;> norm_num <;> omega

theorem log_bounds {j m A : ℕ} (h : Regime j m A) :
    g j * D j < 2^A ∧
    (1 ≤ m → 2^12 * a j * D j^(m+1) < 2^A ∧ 8*g j*D j^2 < 2^A) ∧
    (e j * D j)^20 < 2^(2^A) := by
  obtain ⟨hc,hs,ht,hA⟩ := stops h
  unfold g D a e
  refine ⟨?_,?_,?_⟩
  · rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) hc
  · intro hm
    obtain ⟨ha,hg⟩ := hs hm
    constructor
    · rw [← pow_mul,← pow_add,← pow_add,Nat.mul_comm (b j)]
      exact Nat.pow_lt_pow_right (by decide) ha
    · rw [show (8:ℕ) = 2^3 by decide,← pow_mul,← pow_add,← pow_add,Nat.mul_comm (b j)]
      exact Nat.pow_lt_pow_right (by decide) hg
  · rw [← pow_add,← pow_mul,Nat.mul_comm _ 20]
    exact Nat.pow_lt_pow_right (by decide)
      (ht.trans (Nat.pow_lt_pow_right (by decide) hA))

theorem survival {j m x p A : ℕ} (h : Regime j m A) (hp : 2^(2^A) < p)
    (hx : x ≤ 2^(g j * D j) ∨
      1 ≤ m ∧ (x ≤ 2^(2^12*a j*D j^(m+1)) ∨ x ≤ 2^(8*g j*D j^2))) :
    x < p := by
  obtain ⟨hc,hs,_⟩ := log_bounds h
  apply lt_trans _ hp
  rcases hx with hx | ⟨hm,hx|hx⟩
  · exact lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by decide) hc)
  · exact lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by decide) (hs hm).1)
  · exact lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by decide) (hs hm).2)

theorem triangle {a m r : ℕ} (hm : m ≤ 8) (hr : r ≤ 9) (h : 2*a+m+r ≤ 22) :
    a+m+r ≤ 19 ∧ a+2*m+r ≤ 27 := by omega

theorem not_three_sides {n a b c : ℕ} (hn : 42 ≤ n)
    (ha : a ≤ 27) (hb : b ≤ 27) (hc : c ≤ 27) (sum : a+b+c = 2*n) :
    False := by omega

theorem three_parameters {j m x p : ℕ} (h : j+m ≤ 3) (hp : 2^(2^105) < p)
    (hx : x ≤ 2^(g j * D j) ∨
      1 ≤ m ∧ (x ≤ 2^(2^12*a j*D j^(m+1)) ∨ x ≤ 2^(8*g j*D j^2))) :
    x < p :=
  survival (A := 105) (Or.inr (Or.inr (Or.inl ⟨h,rfl⟩))) hp hx

theorem two_parameters {j m x p : ℕ} (h : j+m ≤ 2) (hp : 2^(2^73) < p)
    (hx : x ≤ 2^(g j * D j) ∨
      1 ≤ m ∧ (x ≤ 2^(2^12*a j*D j^(m+1)) ∨ x ≤ 2^(8*g j*D j^2))) :
    x < p :=
  survival (A := 73) (Or.inr (Or.inr (Or.inr ⟨h,rfl⟩))) hp hx

theorem two_full_sides {n side tip middle other : ℕ} (hn : 43 ≤ n)
    (hs : side ≤ 19) (ht : tip ≤ 4) (hm : middle ≤ 8) (ho : other ≤ 9)
    (sum : n ≤ side+tip+middle+other) : False := by omega

/-- The first four short rows. A fifth one leaves no linear system. -/
theorem local_rows :
    Zakharov.FiveThreshold.radius (Zakharov.FiveThreshold.minor 1) < 2^98 ∧
    Zakharov.FiveThreshold.radius (Zakharov.FiveThreshold.minor 2) < 2^297 ∧
    Zakharov.FiveThreshold.radius (Zakharov.FiveThreshold.minor 3) < 2^894 ∧
    3*5040 < 2^14 ∧ 98+2*297+894+14 ≤ 1600 ∧
    4*297+14 ≤ 1600 ∧ 3*297+894+14 ≤ 1799 ∧ 4*894+14 ≤ 3591 := by
  decide +kernel

theorem masses {n a b c u v w : ℕ} (hn : 43 ≤ n)
    (ha : a ≤ 19) (hb : b ≤ 19) (hc : c ≤ 22)
    (hu : u ≤ 8) (hv : v ≤ 8) (hw : w ≤ 9)
    (hs : 2*n = a+b+c+u+v+w) : False := by omega

def cramerLog (s m : ℕ) := s*(m+17+8)+17+m

theorem log_sizes :
    126*(20000+17+10)+17+20000 < 2^23 ∧
    61*2 ≤ 122 ∧ 6*9*3 ≤ 162 ∧
    cramerLog 122 1600 < 201000 ∧ cramerLog 162 1799 < 298000 ∧
    cramerLog 126 3591 < 460000 ∧
    22-4+1 ≤ 19 ∧ 9-2+1 ≤ 8 ∧
    19*20+19 < 2^9 ∧ 19*9+5+19*9 < 400 ∧
    126+127*5*5185 < 2^22 := by decide +kernel

/-- d bounds degrees, H the log norm, r the local determinant size. -/
def Direct (d H r : ℕ) : Prop :=
    (d = 19 ∧ H = 201000 ∧ r = 2) ∨
    (d = 8 ∧ H = 298000 ∧ r = 3) ∨
    (d = 0 ∧ H = 460000 ∧ r = 1)

theorem direct_bounds {d H r : ℕ} (h : Direct d H r) :
    2*d*(H+400+6) < 2^23 ∧ r*((d+1)*H)+3 < 2^23 ∧
    (max 1 d)*H+894 < 2^22 := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem direct_survival {d H r x p : ℕ} (h : Direct d H r) (hp : 2^(2^23) < p)
    (hx : x ≤ 2^(2*d*(H+400+6)) ∨ x ≤ 2^(r*((d+1)*H)+3)) :
    x < p := by
  obtain ⟨a,b,_⟩ := direct_bounds h
  apply lt_trans _ hp
  rcases hx with hx|hx
  · exact lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by decide) a)
  · exact lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by decide) b)

assert_kernel_only local_rows
assert_kernel_only masses
assert_kernel_only log_sizes
assert_kernel_only direct_bounds
assert_kernel_only direct_survival
#print axioms Zakharov.ScaledThreshold.direct_survival

assert_kernel_only two_parameters
assert_kernel_only two_full_sides
#print axioms Zakharov.ScaledThreshold.two_parameters
assert_kernel_only three_parameters
assert_kernel_only triangle
assert_kernel_only not_three_sides
assert_kernel_only small_minor
assert_kernel_only start
assert_kernel_only step
assert_kernel_only survival
#print axioms Zakharov.ScaledThreshold.survival
end Zakharov.ScaledThreshold
