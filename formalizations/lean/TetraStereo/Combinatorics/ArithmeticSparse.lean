import TetraStereo.Combinatorics.ArithmeticContrast

/-!
# Reading a common label from sparse pair tests (Families 011 and 020)

For two full ratio lists and a third omitting 1, the entire answer string
of a single label determines its projective class, including the zero case.
The last list must contain two distinct elements. In particular the result
works over F₅ with 4 + 4 + 3 tests. This is the sufficiency direction.
-/

namespace ArithmeticReconstruction.Sparse

variable {K : Type*} [Field K] {x y z X Y Z c : K}

def full (x y X Y : K) : Prop :=
  ∀ a : K, a ≠ 0 → (y = a*x ↔ Y = a*X)

def short (x y X Y : K) : Prop :=
  ∀ a : K, a ≠ 0 → a ≠ 1 → (y = a*x ↔ Y = a*X)

theorem full.symm (h : full x y X Y) : full X Y x y :=
  fun a ha => (h a ha).symm

theorem short.symm (h : short x y X Y) : short X Y x y :=
  fun a ha hb => (h a ha hb).symm

theorem full.flip (h : full x y X Y) : full y x Y X := by
  have eqv (a r s : K) (ha : a ≠ 0) : (r = a*s ↔ s = a⁻¹*r) := by
    constructor
    · intro h
      rw [h, inv_mul_cancel_left₀ ha]
    · intro h
      rw [h, mul_inv_cancel_left₀ ha]
  intro a ha
  exact (eqv a x y ha).trans ((h _ (inv_ne_zero ha)).trans (eqv a X Y ha).symm)

/-- A change from zero to nonzero forces the opposite change at the other end. -/
theorem swap_required {r : K} (hr : r ≠ 0) (hr' : r ≠ 1) (h : full x y X Y) (hx : x = 0) (hX : X ≠ 0) :
    y ≠ 0 ∧ Y = 0 := by
  have hy : y ≠ 0 := by
    intro he
    have e := (h 1 one_ne_zero).mp (by simp [hx, he])
    have d := (h r hr).mp (by simp [hx, he])
    exact hr' (mul_right_cancel₀ hX (d.symm.trans e))
  refine ⟨hy, ?_⟩
  by_contra hY
  have e := (h (Y/X) (div_ne_zero hY hX)).mpr (div_mul_cancel₀ Y hX).symm
  exact hy (by simpa [hx] using e)

/-- A swap cannot propagate around the triangle. -/
theorem middle_zero {r s : K} (hr : r ≠ 0) (hr' : r ≠ 1)
    (hs : s ≠ 0) (hs' : s ≠ 1) (hrs : r ≠ s)
    (f : full x y X Y) (g : full y z Y Z) (h : short x z X Z)
    (hy : y = 0) : Y = 0 := by
  by_contra hY
  obtain ⟨hx, hX⟩ := swap_required hr hr' f.flip hy hY
  obtain ⟨_, hZ⟩ := swap_required hr hr' g hy hY
  have er := (h r hr hr').mpr (by simp [hX,hZ])
  have es := (h s hs hs').mpr (by simp [hX,hZ])
  exact hrs (mul_right_cancel₀ hx (er.symm.trans es))

theorem preserve (f : full x y X Y) (hx : x ≠ 0) (hX : X ≠ 0) : y = 0 ↔ Y = 0 := by
  have aux {u v U V : K} (h : full u v U V) (hu : u ≠ 0) (hU : U ≠ 0)
      (hv : v = 0) : V = 0 := by
    by_contra hn
    have e := (h _ (div_ne_zero hn hU)).mpr (div_mul_cancel₀ V hU).symm
    exact mul_ne_zero (div_ne_zero hn hU) hu (e.symm.trans hv)
  exact ⟨aux f hx hX, aux f.symm hX hx⟩

theorem carry (f : full x y X Y) (hx : x ≠ 0) (hX : X ≠ 0) (hc : X = c*x) :
    Y = c*y := by
  by_cases hy : y = 0
  · rw [(preserve f hx hX).mp hy, hy, mul_zero]
  rw [(f _ (div_ne_zero hy hx)).mp (div_mul_cancel₀ y hx).symm, hc,
    mul_left_comm, div_mul_cancel₀ _ hx]

theorem complete (h : short x z X Z) (hx : x ≠ 0) (hX : X ≠ 0)
    (hz : z = 0 ↔ Z = 0) : full x z X Z := by
  intro a ha
  by_cases he : a = 1
  · subst a
    simp only [one_mul]
    have aux {u v U V : K} (g : short u v U V) (hu : u ≠ 0) (hU : U ≠ 0)
        (hv : v = 0 ↔ V = 0) (e : v = u) : V = U := by
      by_contra hn
      have hV : V ≠ 0 := fun h0 => hu (e.symm.trans (hv.mpr h0))
      have hd : V/U ≠ 1 := mt (div_eq_one_iff_eq hU).mp hn
      have eq := (g _ (div_ne_zero hV hU) hd).mpr (div_mul_cancel₀ V hU).symm
      exact hd (mul_right_cancel₀ hu (eq.symm.trans (e.trans (one_mul u).symm)))
    exact ⟨aux h hx hX hz, aux h.symm hX hx hz.symm⟩
  · exact h a ha he

/-- At a common zero, the full list records whether the other coordinate is zero. -/
theorem endpoint (h : full x y X Y) (hx : x = 0) (hX : X = 0) : y = 0 ↔ Y = 0 := by
  simpa [hx, hX] using h 1 one_ne_zero

/-- The two complete lists and the truncated list identify the whole triple up to scale. -/
theorem triple {r s : K} (hr : r ≠ 0) (hr' : r ≠ 1)
    (hs : s ≠ 0) (hs' : s ≠ 1) (hrs : r ≠ s)
    (f : full x y X Y) (g : full y z Y Z) (h : short x z X Z) :
    ∃ c : K, c ≠ 0 ∧ X = c*x ∧ Y = c*y ∧ Z = c*z := by
  have mid : y = 0 ↔ Y = 0 :=
    ⟨middle_zero hr hr' hs hs' hrs f g h, middle_zero hr hr' hs hs' hrs f.symm g.symm h.symm⟩
  by_cases hy : y = 0
  · have hY := mid.mp hy
    have left := endpoint f.flip hy hY
    have right := endpoint g hy hY
    by_cases hx : x = 0
    · have hX := left.mp hx
      by_cases hz : z = 0
      · exact ⟨1, one_ne_zero, by simp [hx,hX], by simp [hy,hY], by simp [hz,right.mp hz]⟩
      · exact ⟨Z/z, div_ne_zero (mt right.mpr hz) hz, by simp [hx,hX], by simp [hy,hY],
          (div_mul_cancel₀ Z hz).symm⟩
    · have hX := mt left.mpr hx
      have hc := (div_mul_cancel₀ X hx).symm
      exact ⟨X/x, div_ne_zero hX hx, hc, by simp [hy,hY], carry (complete h hx hX right) hx hX hc⟩
  · have hY := mt mid.mpr hy
    have hc := (div_mul_cancel₀ Y hy).symm
    exact ⟨Y/y, div_ne_zero hY hy, carry f.flip hy hY hc, hc, carry g hy hY hc⟩

/-- Every linear zero test, including ones involving all three entries, now agrees. -/
theorem all_tests {r s : K} (hr : r ≠ 0) (hr' : r ≠ 1)
    (hs : s ≠ 0) (hs' : s ≠ 1) (hrs : r ≠ s)
    (f : full x y X Y) (g : full y z Y Z) (h : short x z X Z) (u v w : K) :
    u*x + v*y + w*z = 0 ↔ u*X + v*Y + w*Z = 0 := by
  obtain ⟨c,hc,rfl,rfl,rfl⟩ := triple hr hr' hs hs' hrs f g h
  rw [mul_left_comm u c, mul_left_comm v c, mul_left_comm w c, ← mul_add, ← mul_add]
  simp [hc]

assert_kernel_only swap_required
assert_kernel_only complete
assert_kernel_only triple
assert_kernel_only all_tests

end ArithmeticReconstruction.Sparse
