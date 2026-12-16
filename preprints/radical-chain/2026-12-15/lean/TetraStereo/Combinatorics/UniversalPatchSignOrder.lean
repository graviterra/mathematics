import TetraStereo.Combinatorics.UniversalPatchPair

/-! # Order information for exact radical comparisons

The pair of bits (nonnegative, nonpositive) retains equality. The sign
of a sum uses the signs of both operands and of the difference of their
squares. This keeps the signs when a multiplication or a square root
vanishes, including cancellation at a tangent boundary.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Sign

structure Tag where
  up : Bool
  down : Bool

def Tracks (p : Tag) (x : ℝ) : Prop :=
  (p.up = true ↔ 0 ≤ x) ∧ (p.down = true ↔ x ≤ 0)

def rat (x : ℚ) : Tag := ⟨decide (0 ≤ x),decide (x ≤ 0)⟩

def Tag.root (p : Tag) : Tag := ⟨true,p.down⟩

def prod (p q : Tag) : Tag :=
  ⟨(p.up && q.up) || (p.down && q.down),(p.up && q.down) || (p.down && q.up)⟩

def combine (p q diff : Tag) : Tag :=
  ⟨(p.up && q.up) || ((p.up && diff.up) || (q.up && diff.down)),
   (p.down && q.down) || ((p.down && diff.up) || (q.down && diff.down))⟩

theorem tracks_rat (x : ℚ) : Tracks (rat x) x := by
  simp [Tracks,rat]

variable {p q diff : Tag} {x y : ℝ}

theorem Tracks.root (h : Tracks p x) : Tracks p.root (Real.sqrt x) := by
  refine ⟨iff_of_true rfl (Real.sqrt_nonneg _),h.2.trans ?_⟩
  rw [← not_lt,← not_lt,Real.sqrt_pos]

theorem Tracks.prod (a : Tracks p x) (b : Tracks q y) :
    Tracks (prod p q) (x*y) := by
  simp only [Tracks,Sign.prod,Bool.or_eq_true,Bool.and_eq_true,a.1,a.2,b.1,b.2,
    mul_nonneg_iff,mul_nonpos_iff,and_self]

private theorem sum_guard (x y : ℝ) :
    0 ≤ x+y ↔ (0 ≤ x ∧ 0 ≤ y) ∨ (0 ≤ x ∧ 0 ≤ x^2-y^2) ∨ (0 ≤ y ∧ x^2-y^2 ≤ 0) := by
  constructor
  · intro h
    rcases lt_or_ge x 0 with hx|hx
    · right; right
      exact ⟨by linarith,by linarith only [mul_nonneg (by linarith : 0 ≤ y-x) h]⟩
    rcases lt_or_ge y 0 with hy|hy
    · right; left
      exact ⟨hx,by linarith only [mul_nonneg (by linarith : 0 ≤ x-y) h]⟩
    exact Or.inl ⟨hx,hy⟩
  rintro (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩)
  · exact add_nonneg a b
  · by_contra! h
    linarith only [b,mul_neg_of_pos_of_neg (by linarith : 0 < x-y) h]
  by_contra! h
  linarith only [b,mul_neg_of_pos_of_neg (by linarith : 0 < y-x) h]

theorem Tracks.combine (a : Tracks p x) (b : Tracks q y) (d : Tracks diff (x^2-y^2)) :
    Tracks (combine p q diff) (x+y) := by
  simp only [Tracks,Sign.combine,Bool.or_eq_true,Bool.and_eq_true,a.1,a.2,b.1,b.2,d.1,d.2]
  refine ⟨(sum_guard x y).symm,?_⟩
  simpa only [neg_sq,← neg_add,neg_nonneg] using (sum_guard (-x) (-y)).symm

assert_kernel_only tracks_rat
assert_kernel_only Tracks.root
assert_kernel_only Tracks.prod
assert_kernel_only Tracks.combine
end TetraStereo.Combinatorics.Universal.Patch.Sign
