import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local implications in the proof of the operation reduction. The assembly
of grids and the limiting and path arguments are in REDUCTION.md. -/
namespace Graviterra.Grid

variable {L : Type*} [Lattice L]

structure Rank (L : Type*) [Lattice L] where
  r : L → ℝ
  mono : Monotone r
  val : ∀ A B, r (A ⊓ B) + r (A ⊔ B) = r A + r B

variable (m : Rank L)

/-- The increasing marginal inequality on spaces attached to ideals. -/
theorem increasing {A B C D : L} (ab : A ≤ B) (ac : A ≤ C)
    (bc : B ⊓ C = A) (bd : B ≤ D) (cd : C ≤ D) (U : L) :
    m.r (U ⊓ C) - m.r (U ⊓ A) ≤ m.r (U ⊓ D) - m.r (U ⊓ B) := by
  have eq : (U ⊓ B) ⊓ (U ⊓ C) = U ⊓ A := by
    apply le_antisymm
    · rw [← bc]
      exact le_inf (le_trans inf_le_left inf_le_left) (le_inf
        (le_trans inf_le_left inf_le_right) (le_trans inf_le_right inf_le_right))
    · exact le_inf (inf_le_inf le_rfl ab) (inf_le_inf le_rfl ac)
  have e := m.val (U ⊓ B) (U ⊓ C)
  rw [eq] at e
  have bound := m.mono (show (U ⊓ B) ⊔ (U ⊓ C) ≤ U ⊓ D from
      sup_le (inf_le_inf le_rfl bd) (inf_le_inf le_rfl cd))
  linarith only [e, bound]

/-- The four-index grid bound. P includes all prior cells, R' and S'
are unions of the immediate predecessor cells in the two separate grids. -/
theorem grid {R R' S S' P : L} (hr : R' ≤ R) (hs : S' ≤ S)
    (pr : R' ⊓ S ≤ P) (ps : R ⊓ S' ≤ P)
    (a : m.r (R ⊓ S) = m.r R * m.r S)
    (b : m.r (R' ⊓ S) = m.r R' * m.r S)
    (c : m.r (R ⊓ S') = m.r R * m.r S')
    (d : m.r (R' ⊓ S') = m.r R' * m.r S') :
    m.r (P ⊔ (R ⊓ S)) - m.r P ≤ (m.r R - m.r R') * (m.r S - m.r S') := by
  have eq : (R' ⊓ S) ⊓ (R ⊓ S') = R' ⊓ S' := by
    exact le_antisymm (le_inf (le_trans inf_le_left inf_le_left)
      (le_trans inf_le_right inf_le_right))
      (le_inf (inf_le_inf le_rfl hs) (inf_le_inf hr le_rfl))
  have e := m.val (R' ⊓ S) (R ⊓ S')
  rw [eq] at e
  have bound := m.mono (show (R' ⊓ S) ⊔ (R ⊓ S') ≤ P ⊓ (R ⊓ S) from
    le_inf (sup_le pr ps) (sup_le (inf_le_inf hr le_rfl) (inf_le_inf le_rfl hs)))
  linarith only [a,b,c,d,e,bound,m.val P (R ⊓ S)]

/-- Exhausting the total mass forces equality cell by cell. -/
theorem no_slack {ι : Type*} {I : Finset ι} {f g : ι → ℝ}
    (le : ∀ i ∈ I, f i ≤ g i) (eq : ∑ i ∈ I, f i = ∑ i ∈ I, g i) :
    ∀ i ∈ I, f i = g i := by
  intro i hi
  by_contra h
  exact (ne_of_lt (Finset.sum_lt_sum le ⟨i, hi, lt_of_le_of_ne (le i hi) h⟩)) eq

/-- The distance defect of a layer is at most twice the total covariance loss.
a,b are squared input norms and x,y are the pairings with the proposed sum.
The input pairing is zero. All three distances are squared. -/
theorem common_sum {a b x y ma mb err : ℝ}
    (ha : ma = a + (a+b)/4 - x)
    (hb : mb = b + (a+b)/4 - y)
    (mid : err/4 ≤ (ma+mb)/2 - (a+b)/4) :
    err ≤ 2*((a-x)+(b-y)) := by linarith

/-- Using the entire affine time axis, a bounded convex distance is constant. -/
theorem constant_shift (f : ℝ → ℝ) (B : ℝ) (bounded : ∀ t, f t ≤ B)
    (convex : ∀ x y t : ℝ, 0 ≤ t → t ≤ 1 →
      f ((1-t)*x+t*y) ≤ (1-t)*f x+t*f y) (x y : ℝ) :
    f x = f y := by
  suffices h : ∀ a b : ℝ, f a ≤ f b from le_antisymm (h x y) (h y x)
  intro a b
  by_contra! lt
  let t := (f a-f b)/(B-f b+1)
  have e : 0 < B-f b+1 := by linarith [bounded a]
  have t0 : 0 < t := div_pos (by linarith) e
  have t1 : t ≤ 1 := (div_le_iff₀ e).mpr (by linarith [bounded a])
  let c := (a-(1-t)*b)/t
  have coord : (1-t)*b+t*c = a := by
    unfold c
    rw [mul_div_cancel₀ _ t0.ne']
    ring
  have v := convex b c t t0.le t1
  rw [coord] at v
  have aeq : t*(B-f b+1) = f a-f b := div_mul_cancel₀ _ e.ne'
  linarith only [v, aeq, t0, mul_le_mul_of_nonneg_left (bounded c) t0.le]

end Graviterra.Grid

#print axioms Graviterra.Grid.increasing
#print axioms Graviterra.Grid.grid
#print axioms Graviterra.Grid.no_slack
#print axioms Graviterra.Grid.common_sum
#print axioms Graviterra.Grid.constant_shift
