import TetraStereo.Combinatorics.BorrowedBit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! The input consists of the two angular identities for one gate, transport
to three-coordinate subsets, and the product chart for padded totals. -/
namespace Graviterra.TwoMedians
open BorrowedBit Real
noncomputable section

/-- One calibrated three-bit experiment, with both signs. -/
structure Readings where
  overlap : Bool → ℝ
  θ : Bool → ℝ
  distance : Bool → ℝ
  angle : ∀ s, overlap s = 1/2 - θ s / (2*π)
  metric : ∀ s, distance s ^ 2 = 6 - 6 * cos (θ s)

theorem zeroDistance (r : Readings) (half : ∀ s, r.overlap s = 1/2) (s : Bool) :
    r.distance s = 0 := by
  have h : r.θ s / (2 * π) = 0 := by linarith [r.angle s, half s]
  have t : r.θ s = 0 := (div_eq_zero_iff.mp h).resolve_right
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have d := r.metric s
  rw [t, Real.cos_zero] at d
  nlinarith

variable {ι F : Type*} [DecidableEq ι]
/-- 'move' is used only on permutations. The fields express the required
action laws there. The map 'sum' need not be associative or cancellative. -/
structure Chart (ι F : Type*) [DecidableEq ι] (r : Readings) where
  total : Bool → F
  active : ι → Bool → F
  wire : ι → Bool → F
  sum : F → F → F
  move : (Bits ι → Bits ι) → F → F
  comp : ∀ f g, Function.Bijective f → Function.Bijective g → ∀ v,
    move (f ∘ g) v = move f (move g v)
  flip : ∀ i s, move (gate [] i) (total s) = total s
  transport : ∀ {a b t : ι}, a ≠ b → a ≠ t → b ≠ t → ∀ s, r.distance s = 0 →
    move (gate [a,b] t) (total s) = total s
  cancel : ∀ i s, active i s = sum (total s) (wire i (!s))
  action : ∀ u t v w, t ∉ u → move (gate u t) (sum v w) =
    sum (move (gate u t) v) (move (gate u t) w)
  spectator : ∀ {i u t}, t ∉ u → i ∉ u → i ≠ t → ∀ s, move (gate u t) (wire i s) = wire i s

theorem involution (u : List ι) {t : ι} (ht : t ∉ u) :
    Function.Involutive (gate u t) := by
  intro x
  funext i
  by_cases h : i = t
  · subst i
    simp only [atTarget, untouched ht]
    cases x t <;> cases fire u x <;> decide
  simp only [off h]

variable {r : Readings} (C : Chart ι F r)

/-- Fixing the two three-bit medians forces every edge flip of the
active cube to preserve both totals. The extra wire is returned. -/
theorem edge (half : ∀ s, r.overlap s = 1/2) (u : List ι) {t i : ι}
    (nd : u.Nodup) (ht : t ∉ u) (hi : i ∉ u) (it : i ≠ t) (s : Bool) :
    C.move (gate u t) (C.active i s) = C.active i s := by
  let P : (Bits ι → Bits ι) → Prop := fun f =>
    Function.Bijective f ∧ ∀ sign, C.move f (C.total sign) = C.total sign
  have stable : Stable P := by
    constructor
    · rintro f g ⟨hf,ef⟩ ⟨hg,eg⟩
      refine ⟨hf.comp hg, fun k => ?_⟩
      rw [C.comp f g hf hg, eg, ef]
    · intro j
      exact ⟨(involution [] (by simp)).bijective, C.flip j⟩
    · intro a b v ab av bv
      exact ⟨(involution [a,b] (by simp [Ne.symm av, Ne.symm bv])).bijective,
        fun k => C.transport ab av bv k (zeroDistance r half k)⟩
  have full := allControls stable u nd ht hi it
  rw [C.cancel, C.action _ _ _ _ ht, full.2, C.spectator ht hi it]

#print axioms zeroDistance
#print axioms edge
end
end Graviterra.TwoMedians
