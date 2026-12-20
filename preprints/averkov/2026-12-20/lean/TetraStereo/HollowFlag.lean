import TetraStereo.HollowTransfer

/-! Transfer from the geometric estimates in unscaled volume units.
The remaining geometric inputs are enumerated in Hypotheses. -/
namespace Hollow

def vol (X : Data) (r : ℕ) : ℚ := X.mass r / (X.u : ℚ) ^ (r+1)

private theorem upos (X : Data) : 0 < (X.u : ℚ) := by
  exact_mod_cast (show 0 < X.u from X.grid)

theorem scale_vol (X : Data) (r : ℕ) : (X.u : ℚ)^(r+1) * vol X r = X.mass r :=
  mul_div_cancel₀ _ (pow_pos (upos X) (r+1)).ne'

/-- δ bounds the cone volumes of the projected facets from below.
The lifted estimate is needed for the identity on the fibre as well
as for its proper projections. -/
structure Section (X Y : Data) (n : ℕ) where
  dim : X.d = n + Y.d
  grid : Y.u = f X.u n
  δ : ℚ
  cones : (1 / (X.u : ℚ)^n ≤ δ ∧ X.small n) ∨
    (n = 1 ∧ ∃ q : ℚ, vol X n = δ + q ∧ 1 / (X.u : ℚ) ≤ δ ∧ δ ≤ q ∧ q ≤ 1)
  positive : 0 < vol X n
  fibre : ∀ r, 1 ≤ r → r ≤ Y.d → 0 < vol Y r
  lift : ∀ r, 1 ≤ r → r ≤ Y.d →
    vol X (n+r) ≤ vol X n * (vol X n / δ)^r * vol Y r

variable {X Y : Data} {n : ℕ}

theorem Section.step (S : Section X Y n) : Data.Step X Y n := by
  have compare (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ Y.d) :
      X.mass (n+j) ≤ Y.mass j ∧ (X.mass n ≠ f X.u n → X.mass (n+j) < Y.mass j) := by
    have t : Transfer X.u Y.u (vol X n) S.δ n j := by
      rcases S.cones with ⟨hδ,small⟩|⟨rfl,q,eq,hp,hq,hr⟩
      · apply wide_transfer (upos X) S.positive _ hδ
        rw [vol,S.grid]
        exact div_le_div_of_nonneg_right small (pow_pos (upos X) _).le
      · rw [S.grid,eq,show f X.u 1 = X.u * (X.u + 1) from rfl,Nat.cast_mul,
          Nat.cast_add,Nat.cast_one]
        exact narrow_transfer (by exact_mod_cast X.grid) hp hq hr hj
    have b := t.scaled (upos X) (S.fibre j hj hj') (S.lift j hj hj')
    rw [scale_vol,scale_vol,scale_vol,S.grid] at b
    exact b
  exact ⟨S.dim,S.grid,fun j hj j' => (compare j hj j').1,
    fun ne j hj j' => (compare j hj j').2 ne⟩

structure Hypotheses where
  body : Data → Prop
  inside : Data → ℕ → Prop
  interval : ∀ X, body X → X.d = 1 → vol X 1 ≤ 1
  wide : ∀ X, body X → 2 ≤ X.d → X.large → ¬ X.narrow →
    ∃ j, 1 ≤ j ∧ j < X.d ∧ X.small j
  slice : ∀ X, body X → 2 ≤ X.d → X.narrow → ¬ X.small 1 →
    ∃ Y, body Y ∧ Nonempty (Section X Y 1)
  restart : ∀ X, body X → ∀ n, 1 ≤ n → n < X.d → X.small n → inside X n →
    ∃ Y, body Y ∧ Nonempty (Section X Y n)

def Hypotheses.laws (A : Hypotheses) : Laws where
  body := A.body
  inside := A.inside
  interval X hx hd := by
    have h := A.interval X hx hd
    rw [← scale_vol,Data.target,hd]
    have le := mul_le_mul_of_nonneg_left h (sq_nonneg (X.u : ℚ))
    rw [mul_one] at le
    exact le
  wide := A.wide
  slice X hx hd hn hs := by
    obtain ⟨Y,hy,⟨S⟩⟩ := A.slice X hx hd hn hs
    exact ⟨Y,hy,S.step⟩
  restart X hx j hj hlt hs hi := by
    obtain ⟨Y,hy,⟨S⟩⟩ := A.restart X hx j hj hlt hs hi
    exact ⟨Y,hy,S.step⟩

theorem volume_bound (A : Hypotheses) (body : A.body X)
    (h : ∀ j, 1 ≤ j → j < X.d → A.inside X j) :
    vol X X.d ≤ (f X.u (X.d-1) : ℚ)^2 / (X.u : ℚ)^(X.d+1) := by
  exact div_le_div_of_nonneg_right (A.laws.bound body h) (pow_pos (upos X) _).le

end Hollow

assert_kernel_only Hollow.Section.step
assert_kernel_only Hollow.volume_bound
#print axioms Hollow.volume_bound
