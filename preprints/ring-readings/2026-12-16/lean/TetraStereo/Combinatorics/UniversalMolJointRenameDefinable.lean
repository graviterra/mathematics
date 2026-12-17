import TetraStereo.Combinatorics.UniversalMolJointRenameSignal
import TetraStereo.Combinatorics.UniversalMolJointRenameCollisionTransfer

/-!
# Testing equality of two minima at an algebraic base

A shared extra variable is pinned by a polynomial and isolating
rational cuts. Eliminating that variable gives a rational formula
on a pair of poses. The minimizing permutations may be different.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage
open Identify Collision

namespace Sweep

variable {n : ℕ}
abbrev Args (n : ℕ) := Option (Twin (Fin n))
abbrev Side (n : ℕ) := Coord (Fin n) → Twin (Fin n)

def term (side : Side n) (g : Fin n → Fin n) : List (Feature n) → Expr (Args n)
  | [] => 0
  | j :: js => (feature (act g j)).rename (some ∘ side) + .var none * term side g js

def atBase (t : ℝ) (p q : Fin n → V) : Args n → ℝ
  | none => t
  | some i => joined p q i

theorem term_eval (t : ℝ) (p q r : Fin n → V) (side : Side n)
    (e : joined p q ∘ side = encode r) (g : Fin n → Fin n) (js : List (Feature n)) :
    (term side g js).eval (atBase t p q) = read t (values (r ∘ g)) js := by
  induction js with
  | nil => simp [term,read]
  | cons j js ih =>
    rw [term,Expr.eval_add,Expr.eval_mul,ih,Expr.eval_rename,read]
    have val : atBase t p q ∘ (some ∘ side) = encode r := e
    rw [val,feature_eval,decode_encode,act_values]
    rfl

variable (G : Scheme n)

def compareMin (i j : Side n) : Formula (Args n) :=
  Formula.all G.moves fun h => Formula.any G.moves fun g =>
    .le (term i g (labels n)) (term j h (labels n))

theorem compareMin_iff (t : ℝ) (p q a b : Fin n → V) (i j : Side n)
    (e : joined p q ∘ i = encode a) (f : joined p q ∘ j = encode b) :
    (compareMin G i j).Holds (atBase t p q) ↔ signal G t a ≤ signal G t b := by
  simp only [compareMin,Formula.holds_all,Formula.holds_any,Formula.Holds,
    term_eval t p q a i e,term_eval t p q b j f]
  constructor
  · intro all
    obtain ⟨h,hh,eq⟩ := attained G t b
    obtain ⟨g,hg,le⟩ := all h hh
    rw [eq]
    exact (signal_le G t a hg).trans le
  intro le h hh
  obtain ⟨g,hg,eq⟩ := attained G t a
  exact ⟨g,hg,eq.ge.trans (le.trans (signal_le G t b hh))⟩

theorem definable (cs : List (Constraint (Fin n))) {t : ℝ} (alg : IsAlgebraic ℚ t) :
    Definable cs (signal G t) := by
  cases isEmpty_or_nonempty (Twin (Fin n)) with
  | inl empty =>
    refine ⟨.top,fun p q _ _ => ?_⟩
    have eq : p = q := funext fun i => isEmptyElim (Sum.inl (i,0) : Twin (Fin n))
    simp [eq]
  | inr ne =>
    obtain ⟨z⟩ := ne
    obtain ⟨pin,spec⟩ := Hinge.alg_exact (.var none : Expr (Args n)) alg
    let body := pin.and ((compareMin G Sum.inl Sum.inr).and (compareMin G Sum.inr Sum.inl))
    refine ⟨(eliminate none body).rename (fun i => i.getD z),fun p q _ _ => ?_⟩
    rw [Formula.holds_rename,eliminate_iff]
    have upd (u : ℝ) :
        Function.update (joined p q ∘ fun i => i.getD z) none u = atBase u p q := by
      funext i
      cases i <;> simp [Function.comp_def,atBase]
    have good (u : ℝ) :
        body.Holds (atBase u p q) ↔ u = t ∧ signal G u p = signal G u q := by
      rw [Formula.Holds,spec,Formula.Holds,
        compareMin_iff G u p q p q _ _ rfl rfl,
        compareMin_iff G u p q q p _ _ rfl rfl,← le_antisymm_iff]
      rfl
    simp only [upd,good,exists_eq_left]

assert_kernel_only term_eval
assert_kernel_only compareMin_iff
assert_kernel_only definable
end Sweep
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
