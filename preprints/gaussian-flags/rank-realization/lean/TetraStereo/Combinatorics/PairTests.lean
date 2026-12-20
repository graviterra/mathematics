import TetraStereo.Combinatorics.MarginalGaussian
import TetraStereo.Combinatorics.BoxTerms

/-! A countable family of rational polynomial inequalities for a
two-copy experiment. Marginal tail constants are specified by nested
accuracy requirements. Their enumeration need not be effective. -/
namespace Graviterra.PairTests
open MeasureTheory ProbabilityTheory Set BoxTree BoxTerms RankForcing RankForcing.Table
noncomputable section
variable {Λ : Type} {e : Code Λ} {P : Products Λ} {c : Tests}
    {A B : PairData Λ} {α β : Measure ℝ}

/-- Each test is just an inequality between two finite polynomials. -/
def Pass (c : Tests) (p q : Poly) := ∃ j, c j = (p,q)
def Same (c : Tests) (p q : Poly) := Pass c p q ∧ Pass c q p
def Pin (c : Tests) (p : Poly) (a : ℝ) :=
  ∀ m : ℕ, Pass c (.num ⌊m*a⌋₊) (.times (.num m) p) ∧
    Pass c (.times (.num m) p) (.num (⌊m*a⌋₊ + 1))

def Axis (e : Code Λ) (c : Tests) (X : ℚ → Term Λ 1) (α : Measure ℝ) :=
  (∀ p q, p ≤ q → Same c (v e (.meet (X q) (X p))) (v e (X q))) ∧
  (∀ p : ℚ, Pin c (v e (X p)) (α.real (Ici (p:ℝ))))

def err (c : Tests) (p q : Poly) (m : ℕ) :=
  Pass c (.times (.num (m*m)) p) (.plus (.times (.num (m*m)) q) (.num (4+4*m)))

structure Seen (e : Code Λ) (c : Tests) (A B : PairData Λ) (α β : Measure ℝ) : Prop where
  ax : Axis e c A.x α
  ay : Axis e c A.y β
  bx : Axis e c B.x α
  by' : Axis e c B.y β
  same : ∀ p q, Same c (v e (.meet (A.x p) (A.y q))) (v e (.meet (B.x p) (B.y q)))
  independent : ∀ a b, Built A a → Built B b →
    Same c (v e (.meet a b)) (.times (v e a) (v e b))
  mesh : ∀ p q : ℚ, ∀ m : ℕ, 0 < m →
    let g := v e (.meet (rationalMesh A.x B.x m p) (rationalMesh A.y B.y m q))
    let d := v e (.meet (A.x p) (A.y q))
    err c g d m ∧ err c d g m

variable {u : Caps} {x : BoxTree.Table} (sol : Solution u c x)
section
include sol
lemma bound {p q} (h : Pass c p q) : p.read x ≤ q.read x := by
  obtain ⟨j,hj⟩ := h
  simpa only [hj] using sol.2 j
lemma eqn {p q} (h : Same c p q) : p.read x = q.read x :=
  le_antisymm (bound sol h.1) (bound sol h.2)

lemma pin {p a} (ha : 0 ≤ a) (h : Pin c p a) : p.read x = a := by
  by_contra ne
  have pos := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / |p.read x - a|)
  have big := (div_lt_iff₀ pos).mp hm
  have h₁ := bound sol (h m).1
  have h₂ := bound sol (h m).2
  simp only [Poly.read,Nat.cast_add,Nat.cast_one] at h₁ h₂
  have f := Nat.floor_le (show 0 ≤ (m:ℝ)*a by positivity)
  have g := Nat.lt_floor_add_one ((m:ℝ)*a)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at big
  rw [← abs_mul,mul_sub] at big
  exact big.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

lemma errBound {p q m} (hm : 0 < m) (h : err c p q m) :
    p.read x - q.read x ≤ 2 * (2/(m:ℝ)^2 + 2/(m:ℝ)) := by
  have b := bound sol h
  simp only [Poly.read,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] at b
  apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ)^2 by positivity)).mp
  have id : (m:ℝ)^2 * (2 * (2/(m:ℝ)^2 + 2/(m:ℝ))) = 4+4*m := by
    field_simp
    ring
  rw [id]
  linarith only [b]


end

theorem readPair (cover : Covers e P c) (data : Seen e c A B α β)
    (ok : Solution (caps e) c x) :
    Marginals (rules cover ok) A α β ∧ Marginals (rules cover ok) B α β ∧
    SamePairs (rules cover ok) A B ∧ Factor (rules cover ok) A B ∧
    MeshBounds (rules cover ok) A B := by
  refine ⟨⟨fun p q h => eqn ok (data.ax.1 p q h),fun p q h => eqn ok (data.ay.1 p q h),
      fun p => pin ok measureReal_nonneg (data.ax.2 p),
      fun p => pin ok measureReal_nonneg (data.ay.2 p)⟩,
    ⟨fun p q h => eqn ok (data.bx.1 p q h),fun p q h => eqn ok (data.by'.1 p q h),
      fun p => pin ok measureReal_nonneg (data.bx.2 p),
      fun p => pin ok measureReal_nonneg (data.by'.2 p)⟩,
    fun p q => eqn ok (data.same p q),
    fun _ _ ha hb => eqn ok (data.independent _ _ ha hb),?_⟩
  intro p q m hm
  have up := errBound ok hm (data.mesh p q m hm).1
  have lo := errBound ok hm (data.mesh p q m hm).2
  exact abs_le.mpr ⟨by rw [neg_le,neg_sub]; exact lo,up⟩


/-- The selected rules work simultaneously for every pair whose tests
are listed. Each pair can have its own joint probability measure. -/
theorem fromPrefixes (cover : Covers e P c) (feas : Approximate (caps e) c) :
    ∃ R : Term.Rules Λ Term.Valid, Independent P R ∧
      ∀ (A B : PairData Λ) (α β : Measure ℝ) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      Seen e c A B α β → MemLp id 2 α → MemLp id 2 β →
      ∃ μ : Measure (ℝ × ℝ), IsGaussian μ ∧ μ.map Prod.fst = α ∧ μ.map Prod.snd = β ∧
        Matches R A μ ∧ Matches R B μ := by
  refine ⟨selected cover feas,selectedProduct cover feas,?_⟩
  intro A B α β _ _ data hx hy
  obtain ⟨h,k,s,f,m⟩ := readPair cover data (solves _ _ (exactOfApprox _ _ feas))
  exact jointGaussian h k s f m hx hy

#print axioms pin
#print axioms readPair
#print axioms fromPrefixes
end
end Graviterra.PairTests
