import TetraStereo.Combinatorics.ShortDescentDirect

/-!
# Numerical consequences of a doubled-triangle projection

Write a,b,c for the corners and x,y,z for the opposite midpoints.
A saturated line has nine labels, so its two outer masses agree
modulo three by the moment of the line parameter. This reduces the
middle-layer bound to eighteen. The rank-two argument uses a
different scale, with midpoint fibers of mass at most nine.
-/

namespace Zakharov.Transport.Counts

def Side (a b x : ℕ) : Prop :=
  a + b + x ≤ 9 ∧ (a + b + x = 9 → a % 3 = b % 3)

structure Triangle (a b c x y z : ℕ) : Prop where
  ca : a ≤ 4
  cb : b ≤ 4
  cc : c ≤ 4
  mx : x ≤ 4
  my : y ≤ 4
  mz : z ≤ 4
  sx : Side b c x
  sy : Side c a y
  sz : Side a b z

variable {a b c x y z m l : ℕ}

private theorem edge (ha : a ≤ 4) (hb : b ≤ 4) (h : Side a b x)
    (eq : a + b + x = 9) :
    (x = 3 → a = 3 ∧ b = 3) ∧ (x = 4 → a ≠ 3 ∧ b ≠ 3) := by
  have := h.2 eq
  omega

theorem triangle (h : Triangle a b c x y z) : a+b+c+x+y+z ≤ 18 := by
  obtain ⟨ha,hb,hc,hx,hy,hz,sx,sy,sz⟩ := h
  have ux := sx.1
  have uy := sy.1
  have uz := sz.1
  by_contra! big
  have sums : x+y+z = 11 ∨ x+y+z = 12 := by omega
  rcases sums with eq|eq
  · have ex := edge hb hc sx (by omega)
    have ey := edge hc ha sy (by omega)
    have ez := edge ha hb sz (by omega)
    omega
  · have ex : b+c+x = 9 → b ≠ 3 ∧ c ≠ 3 :=
      fun e => (edge hb hc sx e).2 (by omega)
    have ey : c+a+y = 9 → c ≠ 3 ∧ a ≠ 3 :=
      fun e => (edge hc ha sy e).2 (by omega)
    have ez : a+b+z = 9 → a ≠ 3 ∧ b ≠ 3 :=
      fun e => (edge ha hb sz e).2 (by omega)
    omega

theorem complete (h : Triangle a b c x y z) (eq : a+b+c+x+y+z = 18) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x ∧ 0 < y ∧ 0 < z := by
  obtain ⟨_,_,_,hx,hy,hz,⟨sx,_⟩,⟨sy,_⟩,⟨sz,_⟩⟩ := h
  omega

/-- The three levels of model 10. Its base must have mass 21,
forcing two transverse directions there. All six middle sites occur. -/
theorem model10 {base apex : ℕ}
    (big : 42 < m) (double : 2*l < m)
    (total : m = base + (a+b+c+x+y+z) + apex)
    (hb : base ≤ l) (hp : apex ≤ 4) (h : Triangle a b c x y z) :
    m = 43 ∧ l = 21 ∧ base = 21 ∧ apex = 4 ∧ a+b+c+x+y+z = 18 ∧
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < x ∧ 0 < y ∧ 0 < z := by
  have := triangle h
  have eq : a+b+c+x+y+z = 18 := by omega
  exact ⟨by omega,by omega,by omega,by omega,eq,complete h eq⟩

/-- Rank-two root. Each projected side has mass at least 17
and its midpoint is present. -/
theorem root_sides
    (big : 42 < m) (double : 2*l < m) (total : m = a+b+c+x+y+z)
    (hx : x ≤ 9) (hy : y ≤ 9) (hz : z ≤ 9)
    (sx : b+c+x ≤ l) (sy : c+a+y ≤ l) (sz : a+b+z ≤ l) :
    17 ≤ b+c+x ∧ 17 ≤ c+a+y ∧ 17 ≤ a+b+z ∧ 0 < x ∧ 0 < y ∧ 0 < z := by
  omega

/-- A side with one transverse direction has at most 18 labels
and at most 8 over its middle. Both other sides then have 21,
so neither can have only one or two transverse directions if
the spatial one-free-coordinate cap is 20. -/
theorem weak_side
    (big : 42 < m) (double : 2*l < m) (total : m = a+b+c+x+y+z)
    (hx : x ≤ 8) (hy : y ≤ 9) (hz : z ≤ 9)
    (sx : b+c+x ≤ 18) (sy : c+a+y ≤ l) (sz : a+b+z ≤ l) :
    m = 43 ∧ l = 21 ∧ a = 7 ∧ b = 5 ∧ c = 5 ∧ x = 8 ∧ y = 9 ∧ z = 9 ∧
    b+c+x = 18 ∧ c+a+y = 21 ∧ a+b+z = 21 := by
  omega

assert_kernel_only triangle
assert_kernel_only complete
assert_kernel_only model10
assert_kernel_only root_sides
assert_kernel_only weak_side
#print axioms Zakharov.Transport.Counts.triangle
#print axioms Zakharov.Transport.Counts.model10
#print axioms Zakharov.Transport.Counts.weak_side
end Zakharov.Transport.Counts
