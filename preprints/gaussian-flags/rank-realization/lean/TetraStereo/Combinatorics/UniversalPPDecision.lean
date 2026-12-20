import TetraStereo.Combinatorics.UniversalPPSolve
import Mathlib.Tactic.Linarith

/-!
Compile universal inclusion of finite positive-primitive systems to
a single rational linear system. Variables for B are representatives
in the free space on the variables of A. Every membership constraint
and every output equation gets its own list of span coefficients.
-/
namespace Graviterra.UniversalPP
namespace System
variable {Λ : Type*} {n : ℕ} (A B : System Λ n)
abbrev Row (B : System Λ n) := Fin B.rows ⊕ Fin n

def coeff (B : System Λ n) : B.Row → Fin B.vars → ℚ :=
  Sum.elim B.form B.out

def tag (B : System Λ n) : B.Row → Option Λ :=
  Sum.elim B.label (fun _ => none)

def target : B.Row → Fin A.vars → ℚ := Sum.elim (fun _ => 0) A.out

variable [DecidableEq Λ]

def Residuals (x : Fin B.vars → Fin A.vars → ℚ) : Prop :=
  ∀ j : B.Row, value x (B.coeff j) - A.target B j ∈ A.space (B.tag j)

lemma residual_iff (x : Fin B.vars → Fin A.vars → ℚ) :
    Residuals A B x ↔
      (∀ i, value (fun k => (A.space none).mkQ (x k)) (B.form i) ∈ mark A.marks (B.label i)) ∧
      (∀ j, value (fun k => (A.space none).mkQ (x k)) (B.out j) = A.point j) := by
  unfold Residuals
  simp only [← A.mem_mark, map_sub, ← value_map]
  constructor
  · intro h
    exact ⟨fun i => by simpa [coeff, tag, target] using h (.inl i),
      fun j => by simpa [coeff, tag, target, mark, point, sub_eq_zero] using h (.inr j)⟩
  rintro ⟨h1,h2⟩ (i | j)
  · simpa [coeff, tag, target] using h1 i
  simpa [coeff, tag, target, mark, point, sub_eq_zero] using h2 j

theorem residual_test :
    Holds B A.marks A.point ↔ ∃ x, Residuals A B x := by
  constructor
  · rintro ⟨y,hy⟩
    choose x hx using fun i => (A.space none).mkQ_surjective (y i)
    refine ⟨x, (A.residual_iff B x).mpr ?_⟩
    simpa only [hx] using hy
  rintro ⟨x,hx⟩
  exact ⟨_, (A.residual_iff B x).mp hx⟩

abbrev Unknown := (Fin B.vars × Fin A.vars) ⊕ (B.Row × Fin A.rows)
abbrev Index := B.Row × Fin A.vars

def matrix : (A.Unknown B → ℚ) →ₗ[ℚ] (A.Index B → ℚ) where
  toFun x p :=
    (∑ i, B.coeff p.1 i * x (.inl (i,p.2))) -
      ∑ i, A.allowed (B.tag p.1) i p.2 * x (.inr (p.1,i))
  map_add' x y := by
    funext p
    simp [mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext p
    simp [mul_sub, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

def rhs (p : A.Index B) := A.target B p.1 p.2

lemma matrix_eq (x : A.Unknown B → ℚ) :
    A.matrix B x = A.rhs B ↔ ∀ j : B.Row,
       (∑ i, x (.inr (j,i)) • A.allowed (B.tag j) i) =
          value (fun k l => x (.inl (k,l))) (B.coeff j) - A.target B j := by
  rw [funext_iff]
  simp only [Prod.forall]
  apply forall_congr'
  intro j
  rw [funext_iff]
  apply forall_congr'
  intro l
  simp [matrix, rhs, value_apply, Finset.sum_apply, mul_comm]
  constructor <;> intro h <;> linarith

lemma flatten : (∃ x, Residuals A B x) ↔ ∃ x, A.matrix B x = A.rhs B := by
  constructor
  · rintro ⟨x,hx⟩
    have coeffs (j : B.Row) := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hx j)
    choose c hc using coeffs
    refine ⟨Sum.elim (fun p => x p.1 p.2) (fun p => c p.1 p.2), ?_⟩
    rw [matrix_eq]
    exact hc
  rintro ⟨x,hx⟩
  rw [matrix_eq] at hx
  refine ⟨fun k l => x (.inl (k,l)), fun j => ?_⟩
  exact (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨fun i => x (.inr (j,i)), hx j⟩

def check : Bool := Solver.test Cover.all (A.matrix B) (A.rhs B)

theorem check_iff : A.check B = true ↔ Includes A B := by
  rw [check, Solver.solve, inclusion_iff, residual_test, flatten]

instance : Decidable (Includes A B) := decidable_of_iff _ (A.check_iff B)

/-- If a comparison fails, the universal quotient itself is a counterexample. -/
theorem witness (h : A.check B = false) :
    Holds A A.marks A.point ∧ ¬Holds B A.marks A.point := by
  refine ⟨A.universal, fun hb => ?_⟩
  have ht := (A.check_iff B).mpr ((inclusion_iff A B).mpr hb)
  simp [h] at ht

#print axioms check_iff
#print axioms witness
end System
namespace Examples
private def cut (l : Option Bool) : System Bool 1 where
  vars := 1
  rows := 1
  label := fun _ => l
  form := fun _ _ => 1
  out := fun _ _ => 1

/-- Two variables satisfying x = 2y, with y in the marked subspace,
and with output x. An unmarked second row forces both variables to zero. -/
private def doubled (l : Option Bool) : System Bool 1 where
  vars := 2
  rows := 2
  label i := if i = 0 then none else l
  form i j := if i = 0 then (if j = 0 then 1 else -2) else (if j = 0 then 0 else 1)
  out _ j := if j = 0 then 1 else 0

private def repeatMark (b : Bool) : System Bool 1 where
  vars := 1
  rows := 2
  label i := some (if i = 0 then true else b)
  form i _ := if i = 0 then 1 else -3
  out := fun _ _ => 1

#guard (doubled (some true)).check (cut (some true))
#guard (cut (some true)).check (doubled (some true))
#guard !((doubled (some true)).check (cut (some false)))
#guard (doubled none).check (cut (some true))
#guard !((cut (some true)).check (doubled none))
#guard (cut (some true)).check (repeatMark true)
#guard !((cut (some true)).check (repeatMark false))

end Examples
end Graviterra.UniversalPP
