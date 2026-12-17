import TetraStereo.Combinatorics.UniversalMolJointCountMeter
import TetraStereo.Combinatorics.UniversalMolJointLinearMeter

/-!
# Direct rank filtering for a linear cut polynomial

A nonzero linear coefficient gives one real root, of rank zero.
Reject higher ranks immediately and test the original formula directly
at the rational root. Other coefficient shapes use the general rank
predicate, which also handles vanishing and repeated polynomials.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
open Universal Universal.Cell Universal.Work HexagonCage.Runtime Polynomial

theorem linear_roots {q : List ℚ} {j : ℕ} {r : ℚ} (h : linear (q,j) = some r) :
    realRoots q = {(r : ℝ)} := by
  ext t
  rw [Finset.mem_singleton]
  constructor
  · intro ht
    exact linear_spec (c := (q,rootRank q t)) ⟨ht,rfl⟩ h
  rintro rfl
  rw [mem_realRoots]
  unfold linear at h
  split at h
  · rename_i a b he
    change q = [a,b] at he
    split at h
    · contradiction
    rename_i hb
    rw [he,← Option.some.inj h]
    constructor
    · intro eq
      have e := congrArg (fun p : ℚ[X] => p.coeff 1) eq
      exact hb (by simpa [readCoeffs,coeff_X_mul] using e)
    · have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      simp [readCoeffs]
      field_simp
      ring
  contradiction

theorem linear_represents_iff {q : List ℚ} {j : ℕ} {r : ℚ}
    (h : linear (q,j) = some r) (t : ℝ) :
    Represents (q,j) t ↔ t = (r : ℝ) ∧ j = 0 := by
  simp only [Represents,linear_roots h,Finset.mem_singleton]
  apply and_congr_right
  rintro rfl
  simp [rootRank,linear_roots h,Finset.filter_singleton,eq_comm]

variable (f : Formula Unit) (q : List ℚ) (j : ℕ)

def fastRankM : Meter Bool :=
  (linearM (q,j)).next fun a =>
    match a with
    | some r => (unitOp (decide (j = 0))).next fun first =>
      if first then checkM (fun _ => r) f else unitOp false
    | none => rankAcceptM f q j

def fastRankCost :=
  let tail := match linear (q,j) with
    | some _ => 1 + (if j = 0 then formulaNodes f else 1) + 1
    | none => rankAcceptCost f q j
  linearCost (q,j) + tail + 1

@[simp] theorem fastRankM_out : (fastRankM f q j).out = rankAccept f q j := by
  cases h : linear (q,j) with
  | none => simp only [fastRankM,Meter.next,linearM_out,h,rankAcceptM_out]
  | some r =>
    apply Bool.eq_iff_iff.mpr
    rw [rankAccept_iff]
    simp only [fastRankM,Meter.next,linearM_out,h,unitOp,linear_represents_iff h,decide_eq_true_eq]
    by_cases z : j = 0 <;> simp [z,Formula.check_iff,ray]

theorem fastRankM_steps : (fastRankM f q j).steps = fastRankCost f q j := by
  cases h : linear (q,j) with
  | none =>
    simp only [fastRankM,Meter.next,linearM_out,h,linearM_steps,rankAcceptM_steps,fastRankCost]
  | some r =>
    simp only [fastRankM,Meter.next,linearM_out,h,linearM_steps,fastRankCost,unitOp,
      decide_eq_true_eq]
    split <;> simp only [checkM_steps]

#guard (fastRankM (.eq (.var ()) 0) [0,1] 0).out
#guard (fastRankM (.eq (.var ()) (.rat (7/2))) [7,-2] 0).out
#guard !(fastRankM (.lt (.var ()) (.rat (7/2))) [7,-2] 0).out
#guard !(fastRankM .top [0,1] 1).out
#guard (fastRankM (.eq (.var ()) 0) [0,1] 0).steps == 11
#guard (fastRankM .top [0,1] 2).steps == 9

assert_kernel_only linear_roots
assert_kernel_only linear_represents_iff
assert_kernel_only fastRankM_out
assert_kernel_only fastRankM_steps

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Sheets
