import TetraStereo.Combinatorics.UniversalMolJointRenameBlend
import TetraStereo.Combinatorics.UniversalMolJointSquareFoldReplayNoise

/-!
# The upper bound with perfect identification at zero error

At any prescribed positive error, take a sufficiently small tilt.
The strict inequality below will be necessary between the two
endpoints of the rising segment, including the lower endpoint.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
open Rename Moment

variable {L δ r u : ℝ}

def Achieves (L δ r : ℝ) :=
  ∃ f, ContinuousOn f (Realizes rows) ∧ Gain f L ∧ Separates f ∧
    ReplayBound ordered f δ r

theorem blend_error (scale : 0 < L) (lo : 0 < u) {p : Map4} (hp : Realizes rows p) :
    |blend L u p - L*major p| ≤ 4*L*u := by
  obtain ⟨a,b,c⟩ := (sorted_range _ _).mp ⟨p,hp,rfl,rfl⟩
  rw [blend,show L*((1-u)*major p + u*minor p)-L*major p =
    -(L*u*(major p-minor p)) by ring,abs_neg,abs_of_nonneg
      (mul_nonneg (mul_pos scale lo).le (sub_nonneg.mpr b))]
  exact (mul_le_mul_of_nonneg_left (show major p-minor p ≤ 4 by linarith)
    (mul_pos scale lo).le).trans_eq (by ring)

theorem blend_bound (scale : 0 < L) (lo : 0 < u) (diam : 2 ≤ r)
    (enough : 2*δ + 8*L*u ≤ r*L) :
    ReplayBound ordered (blend L u) δ r := by
  intro p q hp hq e
  have a := abs_le.mp (blend_error scale lo hp.fit)
  have b := abs_le.mp (blend_error scale lo hq.fit)
  have c := abs_le.mp e
  simp only [ordered,Prod.dist_eq,Real.dist_eq,max_le_iff]
  constructor
  · apply (mul_le_mul_iff_right₀ scale).mp
    rw [show L * |major p - major q| = |L * (major p - major q)| by
      rw [abs_mul,abs_of_pos scale],abs_le]
    constructor <;> linarith
  obtain ⟨i,j,k⟩ := (sorted_range _ _).mp ⟨p,hp.fit,rfl,rfl⟩
  obtain ⟨l,m,n⟩ := (sorted_range _ _).mp ⟨q,hq.fit,rfl,rfl⟩
  rw [abs_le]
  constructor <;> linarith only [i,j,k,l,m,n,diam]

theorem tilt (scale : 0 < L) (diam : 2 ≤ r) (room : 2*δ/L < r) :
    Achieves L δ r := by
  have pos : (0:ℝ) < (r*L-2*δ)/(8*L) :=
    div_pos (sub_pos.mpr ((div_lt_iff₀ scale).mp room)) (by positivity)
  obtain ⟨u,ht,lo,h⟩ := ((Algebraic.countable ℚ ℝ).dense_compl ℝ).exists_mem_open
    isOpen_Ioo (Set.nonempty_Ioo.mpr (lt_min zero_lt_one pos))
  obtain ⟨hi,up⟩ := lt_min_iff.mp h
  refine ⟨blend L u,(continuous_blend _ _).continuousOn,gain_blend scale lo.le hi.le,
    separates_blend scale ht,blend_bound scale lo diam ?_⟩
  linarith only [(lt_div_iff₀ (by positivity : 0 < 8*L)).mp up]

theorem limiting (scale : 0 < L) (δ : ℝ) (big : 4 ≤ r) : Achieves L δ r := by
  obtain ⟨u,ht,lo,hi⟩ := ((Algebraic.countable ℚ ℝ).dense_compl ℝ).exists_mem_open
    isOpen_Ioo (Set.nonempty_Ioo.mpr (zero_lt_one : (0:ℝ) < 1))
  refine ⟨blend L u,(continuous_blend _ _).continuousOn,gain_blend scale lo.le hi.le,
    separates_blend scale ht,?_⟩
  intro p q hp hq _
  obtain ⟨i,j,k⟩ := (sorted_range _ _).mp ⟨p,hp.fit,rfl,rfl⟩
  obtain ⟨l,m,n⟩ := (sorted_range _ _).mp ⟨q,hq.fit,rfl,rfl⟩
  simp only [ordered,Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le]
  constructor <;> constructor <;> linarith

theorem exact_zero (scale : 0 < L) : Achieves L 0 0 := by
  obtain ⟨f,c,g,s,_⟩ := limiting (r := 4) scale 0 le_rfl
  exact ⟨f,c,g,s,(replay_jump c fun p q hp hq => (s p q hp hq).mp).1⟩

assert_kernel_only blend_error
assert_kernel_only blend_bound
assert_kernel_only tilt
assert_kernel_only limiting
assert_kernel_only exact_zero
end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line.Pose.Source.Four.Fold
