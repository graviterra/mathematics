import TetraStereo.Combinatorics.UniversalMolJointRenameFilter

/-!
# A universal scalar for algebraic feature vectors

One base works simultaneously for every fixed index list and algebraic
entries. The two inputs being compared use the same index list.
This is a theorem about equality of exact real numbers.
It gives no finite-precision decoding rule.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
open Universal Universal.Cell HexagonStrip HexagonCage

namespace Sweep
open Polynomial
noncomputable section

variable {J : Type}

def read (t : ℝ) (v : J → ℝ) : List J → ℝ
  | [] => 0
  | j :: js => v j + t * read t v js

def word {K : Type} [CommRing K] (v : J → K) : List J → K[X]
  | [] => 0
  | j :: js => C (v j) + X * word v js

theorem word_injective {K : Type} [Field K] {v w : J → K} (js : List J)
    (h : word v js = word w js) : ∀ j ∈ js, v j = w j := by
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [word,word] at h
    have head : v j = w j := by simpa using congrArg (eval 0) h
    rw [head] at h
    exact List.forall_mem_cons.mpr ⟨head,ih (mul_left_cancel₀ X_ne_zero (add_left_cancel h))⟩

abbrev A := ↥(algebraicClosure ℚ ℝ)
def AlgebraicVector (v : J → ℝ) := ∀ j, IsAlgebraic ℚ (v j)

def coeffs (v : J → ℝ) (hv : AlgebraicVector v) (j : J) : A :=
  ⟨v j,mem_algebraicClosure_iff.mpr (hv j)⟩

theorem evaluate (t : ℝ) {v : J → ℝ} (hv : AlgebraicVector v) (js : List J) :
    aeval t (word (coeffs v hv) js) = read t v js := by
  induction js with
  | nil => simp [word,read]
  | cons j js ih =>
    rw [word,read,map_add,map_mul,aeval_C,aeval_X,ih]
    rfl

theorem read_injective {t : ℝ} (ht : Transcendental ℚ t)
    {v w : J → ℝ} (hv : AlgebraicVector v) (hw : AlgebraicVector w)
    (js : List J) (all : ∀ j, j ∈ js) (eq : read t v js = read t w js) : v = w := by
  rw [← evaluate t hv,← evaluate t hw] at eq
  have same := (transcendental_iff_injective.mp ht.algebraicClosure) eq
  exact funext fun j => congrArg Subtype.val (word_injective js same j (all j))

end
assert_kernel_only word_injective
assert_kernel_only evaluate
assert_kernel_only read_injective

end Sweep
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Rename
