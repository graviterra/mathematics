import TetraStereo.Combinatorics.UniversalMolJointRenameSignal
import TetraStereo.Combinatorics.UniversalMolJointSquareFoldNoise

/-!
# Exact discrimination with a prescribed gain

Tilt a longest-diagonal reading by an arbitrarily small
transcendental fraction of the shorter diagonal. The same real
parameter works for every algebraic replay of the ring.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename Moment

def Separates (f : Map4 → ℝ) :=
  ∀ p q, Replays rows p → Replays rows q → (f p = f q ↔ Related ringGroup p q)

noncomputable def blend (L u : ℝ) (p : Map4) :=
  L * ((1-u)*major p + u*minor p)

theorem continuous_blend (L u : ℝ) : Continuous (blend L u) := by
  unfold blend major minor A B
  fun_prop

variable {L u : ℝ}

theorem sorted_algebraic {p : Map4} (hp : Replays rows p) :
    IsAlgebraic ℚ (major p) ∧ IsAlgebraic ℚ (minor p) := by
  have a : IsAlgebraic ℚ (A p) := ((replays_iff _ _).mp hp).2 0 2
  have b : IsAlgebraic ℚ (B p) := ((replays_iff _ _).mp hp).2 1 3
  rcases le_total (A p) (B p) with h|h
  · rw [major,minor,max_eq_right h,min_eq_left h]
    exact ⟨b,a⟩
  rw [major,minor,max_eq_left h,min_eq_right h]
  exact ⟨a,b⟩

theorem separates_blend (scale : 0 < L) (ht : Transcendental ℚ u) :
    Separates (blend L u) := by
  intro p q hp hq
  rw [sorted_iff (edges ((replays_iff _ _).mp hp).1) (edges ((replays_iff _ _).mp hq).1)]
  constructor
  · intro eq
    unfold blend at eq
    have e := mul_left_cancel₀ scale.ne' eq
    let v (p : Map4) (b : Bool) := if b then minor p - major p else major p
    have alg (r : Map4) (h : Replays rows r) : Sweep.AlgebraicVector (v r) := by
      obtain ⟨x,y⟩ := sorted_algebraic h
      intro b
      cases b
      · exact x
      exact y.sub x
    have a : Sweep.read u (v p) [false,true] = Sweep.read u (v q) [false,true] := by
      simp only [Sweep.read,v,Bool.false_eq_true,if_false,if_true,mul_zero,add_zero]
      linarith
    have same := Sweep.read_injective ht (alg p hp) (alg q hq) [false,true] (by decide) a
    have h : major p = major q := congrFun same false
    have k : minor p - major p = minor q - major q := congrFun same true
    rw [h] at k
    exact ⟨h,sub_left_inj.mp k⟩
  rintro ⟨a,b⟩
  rw [blend,blend,a,b]

theorem gain_blend (scale : 0 < L) (lo : 0 ≤ u) (hi : u ≤ 1) :
    Gain (blend L u) L := by
  intro a b c d h k
  obtain ⟨_,x,y⟩ := sample_spec h
  obtain ⟨_,v,w⟩ := sample_spec k
  let M := max |a-c| |b-d|
  have ha := abs_le.mp (le_max_left |a-c| |b-d|)
  have hb := abs_le.mp (le_max_right |a-c| |b-d|)
  have both : |max a b - max c d| ≤ M ∧ |min a b - min c d| ≤ M := by
    rcases le_total a b with t|t <;> rcases le_total c d with s|s <;>
      simp only [max_eq_right t,max_eq_left t,max_eq_right s,max_eq_left s,
        min_eq_right t,min_eq_left t,min_eq_right s,min_eq_left s,abs_le,M] <;>
      constructor <;> constructor <;> linarith
  rw [blend,blend,major,major,minor,minor,x,y,v,w,← mul_sub,abs_mul,abs_of_pos scale]
  apply mul_le_mul_of_nonneg_left _ scale.le
  rw [add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg lo,abs_of_nonneg (sub_nonneg.mpr hi)]
  exact (add_le_add (mul_le_mul_of_nonneg_left both.1 (sub_nonneg.mpr hi))
    (mul_le_mul_of_nonneg_left both.2 lo)).trans_eq (by unfold M; ring)

assert_kernel_only continuous_blend
assert_kernel_only sorted_algebraic
assert_kernel_only separates_blend
assert_kernel_only gain_blend
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
