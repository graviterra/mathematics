import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Testing a parenthesized sum against a joint report

The cone assumptions are the polarization formula for squared distance,
homogeneity under nonnegative dilation and the squared midpoint inequality.
No associativity, superadditivity or Cauchy inequality is assumed.
-/
noncomputable section
namespace Gaussian.Tree

def distSq {F : Type*} (p : F → F → ℝ) (X Y : F) : ℝ :=
  p X X + p Y Y - 2 * p X Y

structure Cone (F : Type*) where
  pair : F → F → ℝ
  dilate : ℝ → F → F
  mid : F → F → F
  symm : ∀ X Y, pair X Y = pair Y X
  ray : ∀ X Y t, 0 ≤ t → pair (dilate t X) Y = t * pair X Y
  nonneg : ∀ X Y, 0 ≤ distSq pair X Y
  separate : ∀ X Y, distSq pair X Y ≤ 0 → X = Y
  midpoint : ∀ D X Y, 4 * distSq pair D (mid X Y) ≤
    2 * distSq pair D X + 2 * distSq pair D Y - distSq pair X Y

variable {F : Type*} (C : Cone F)

namespace Cone

def energy (X : F) := C.pair X X
def join (X Y : F) := C.dilate 2 (C.mid X Y)

theorem energy_ray (X : F) {t : ℝ} (ht : 0 ≤ t) :
    C.energy (C.dilate t X) = t ^ 2 * C.energy X := by
  unfold energy
  rw [C.ray _ _ _ ht, C.symm X, C.ray _ _ _ ht]
  ring

theorem radial (X Y : F) {t : ℝ} (ht : 0 ≤ t) :
    distSq C.pair (C.dilate t X) Y =
      t ^ 2 * C.energy X + C.energy Y - 2 * t * C.pair X Y := by
  unfold distSq
  rw [C.ray X Y t ht, ← energy, C.energy_ray X ht]
  unfold energy
  ring

theorem positive (X : F) : 0 ≤ C.energy X := by
  have h := C.nonneg (C.dilate 0 X) X
  rw [C.radial X X le_rfl] at h
  simpa using h

/-- A positive defect would grow without bound on the ray through D. -/
theorem super (D X Y : F) :
    C.pair D X + C.pair D Y ≤ C.pair D (C.join X Y) := by
  unfold join
  rw [C.symm D (C.dilate _ _), C.ray _ _ _ zero_le_two, C.symm (C.mid X Y)]
  let δ := C.pair D X + C.pair D Y - 2 * C.pair D (C.mid X Y)
  let b := 2 * C.energy X + 2 * C.energy Y
  have hb : 0 < b + 1 := by unfold b; linarith [C.positive X, C.positive Y]
  by_contra! h
  have hd : 0 < δ := sub_pos.mpr h
  let t := (b + 1) / δ
  have ht : 0 ≤ t := (div_pos hb hd).le
  have eq : t * δ = b + 1 := div_mul_cancel₀ _ hd.ne'
  have m := C.midpoint (C.dilate t D) X Y
  rw [C.radial _ _ ht, C.radial _ _ ht, C.radial _ _ ht] at m
  unfold δ b at eq
  linarith only [eq, m, C.positive X, C.positive Y, C.positive (C.mid X Y), C.nonneg X Y]

theorem energy_join (X Y : F) :
    C.energy (C.join X Y) = C.energy X + C.energy Y + 2 * C.pair X Y := by
  have upper := C.midpoint (C.dilate 0 X) X Y
  rw [C.radial _ _ le_rfl, C.radial _ _ le_rfl, C.radial _ _ le_rfl] at upper
  have lower := C.super (C.mid X Y) X Y
  unfold join at lower ⊢
  rw [C.symm _ (C.dilate _ _), C.ray _ _ _ zero_le_two] at lower
  rw [C.energy_ray _ zero_le_two]
  have a := C.midpoint X X Y
  have b := C.midpoint Y X Y
  unfold distSq at upper a b
  unfold energy at upper ⊢
  rw [C.symm Y X, C.symm Y (C.mid X Y)] at b
  rw [C.symm X (C.mid X Y)] at a
  linarith only [upper, lower, a, b]

/-- The comparable-pair identities give a bound involving both the
entropy deficit and the squared displacement from the joint flag. -/
theorem joint_bound {X Y J : F}
    (hx : C.pair J X = C.energy X) (hy : C.pair J Y = C.energy Y) :
    C.energy X + C.energy Y - C.energy J + distSq C.pair J (C.join X Y)
      ≤ 2 * C.pair X Y := by
  have e := C.energy_join X Y
  unfold distSq
  unfold energy at hx hy e ⊢
  linarith only [hx, hy, e, C.super J X Y]

end Cone

inductive SumTree (F : Type*) where
  | leaf (X : F)
  | node (left right : SumTree F)

namespace SumTree

def value : SumTree F → F
  | leaf X => X
  | node l r => C.join (value l) (value r)

def total : SumTree F → ℝ
  | leaf X => C.energy X
  | node l r => total l + total r

/-- The comparable-pair identity (O2) is needed only at the leaves. -/
def tests (J : F) : SumTree F → Prop
  | leaf X => C.pair J X = C.energy X
  | node l r => tests J l ∧ tests J r

theorem total_nonneg (T : SumTree F) : 0 ≤ total C T := by
  induction T with
  | leaf X => exact C.positive X
  | node _ _ h k => exact add_nonneg h k

variable {C} {J : F} {T : SumTree F}

theorem test_bound (h : tests C J T) : total C T ≤ C.pair J (value C T) := by
  induction T with
  | leaf X => exact (show C.pair J X = C.energy X from h).ge
  | node l r hl hr =>
    exact (add_le_add (hl h.1) (hr h.2)).trans (C.super J (value C l) (value C r))

/-- The excess dominates the entropy deficit plus the squared displacement. -/
theorem excess (h : tests C J T) :
    total C T - C.energy J + distSq C.pair J (value C T) ≤
      C.energy (value C T) - total C T := by
  unfold distSq Cone.energy
  linarith only [test_bound h]

theorem strict (h : tests C J T) (gap : C.energy J < total C T) :
    total C T < C.energy (value C T) := by
  linarith only [excess h, gap, C.nonneg J (value C T)]

/-- Multiplicative bound, including a degenerate joint report. -/
theorem bound (h : tests C J T) :
    total C T ^ 2 ≤ C.energy J * C.energy (value C T) := by
  have ht := total_nonneg C T
  have hp := test_bound h
  rcases (C.positive J).eq_or_lt with hz | hj
  · have he : C.dilate 0 J = J := by
      apply C.separate
      rw [C.radial _ _ le_rfl, ← hz]
      simp
    have hu := C.ray J (value C T) 0 le_rfl
    rw [he, zero_mul] at hu
    rw [le_antisymm (hp.trans_eq hu) ht, ← hz]
    simp
  · let t := total C T / C.energy J
    have hn : 0 ≤ t := div_nonneg ht hj.le
    have eq : t * C.energy J = total C T := div_mul_cancel₀ _ hj.ne'
    have hd := C.nonneg (C.dilate t J) (value C T)
    rw [C.radial _ _ hn] at hd
    have k : t * total C T ≤ C.energy (value C T) := by
      linarith only [hd, mul_le_mul_of_nonneg_left hp hn, congrArg (fun x => t * x) eq]
    linarith only [mul_le_mul_of_nonneg_left k hj.le, congrArg (fun x => x * total C T) eq]

/-- Joint flags supplied at all nodes. Each split uses entropy subadditivity,
the comparable-pair law, and an upper bound of zero on the pairing only
when entropy adds. The last hypothesis is the independent-pair input. -/
inductive Diagram (C : Cone F) : F → SumTree F → Prop where
  | leaf (X : F) : Diagram C X (.leaf X)
  | node {X Y J : F} {l r : SumTree F}
      (left : Diagram C X l) (right : Diagram C Y r)
      (hx : C.pair J X = C.energy X) (hy : C.pair J Y = C.energy Y)
      (sub : C.energy J ≤ C.energy X + C.energy Y)
      (ind : C.energy J = C.energy X + C.energy Y → C.pair X Y ≤ 0) :
      Diagram C J (.node l r)

theorem Diagram.additive (d : Diagram C J T) :
    C.energy J ≤ total C T ∧ (C.energy J = total C T → J = value C T) := by
  induction d with
  | leaf X => exact ⟨le_rfl, fun _ => rfl⟩
  | @node X Y J l r _ _ hx hy sub ind hl hr =>
    simp only [value, total]
    refine ⟨sub.trans (add_le_add hl.1 hr.1), ?_⟩
    intro e
    have he := le_antisymm sub ((add_le_add hl.1 hr.1).trans_eq e.symm)
    rw [← hl.2 (by linarith only [hr.1, hl.1, e, he]),
      ← hr.2 (by linarith only [hr.1, hl.1, e, he])]
    apply C.separate
    linarith only [C.joint_bound hx hy, he, ind he]

/-- Under the stated node hypotheses the sum has the total leaf energy
exactly when the joint report has that energy. -/
theorem criterion (h : tests C J T) (d : Diagram C J T) :
    C.energy (value C T) = total C T ↔ C.energy J = total C T := by
  constructor
  · intro he
    exact d.additive.1.eq_or_lt.resolve_right (fun gap => (strict h gap).ne he.symm)
  · intro he
    rw [← d.additive.2 he, he]

end SumTree

set_option format.width 200
#print axioms Cone.super
#print axioms Cone.energy_join
#print axioms Cone.joint_bound
#print axioms SumTree.test_bound
#print axioms SumTree.excess
#print axioms SumTree.strict
#print axioms SumTree.bound
#print axioms SumTree.Diagram.additive
#print axioms SumTree.criterion
end Gaussian.Tree
