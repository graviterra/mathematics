import TetraStereo.HollowChord

/-!
# A common integer shear for the whole outer part of a difference body

The two inequalities hold simultaneously at all scales J > L along v.
No continuity of extremizers in the fibres is needed.
-/

open Set
open scoped Pointwise

namespace Hollow.Chord

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {K : Set (E × ℝ)} {x v : E} {L J T a b : ℝ}

private theorem no_crossing (hK : Convex ℝ K) (hd : liftBound K v L)
    (hj : L < J) (ht : L < T)
    (ha : (J • v,a) ∈ K - K) (hb : (T • v,b) ∈ K - K)
    (k : ℤ) (h1 : a < J*k) (h2 : T*k < b) : False := by
  let p := b-T*k
  let q := J*k-a
  have hp : 0 < p := sub_pos.mpr h2
  have hq : 0 < q := sub_pos.mpr h1
  have h := add_pos hp hq
  let r := p/(p+q)
  let s := q/(p+q)
  have hr : 0 < r := div_pos hp h
  have hs : 0 < s := div_pos hq h
  have he : r+s = 1 := by
    dsimp [r,s]
    rw [← add_div,div_self h.ne']
  have hc := (hK.sub hK) ha hb hr.le hs.le he
  have hu : r*J+s*T ≤ L := by
    apply hd k
    change (r • (J • v) + s • (T • v),r*a+s*b) ∈ K - K at hc
    have heq : r*a+s*b = (r*J+s*T)*k := by
      dsimp [r,s]
      field_simp
      dsimp [p,q]
      ring
    rwa [smul_smul, smul_smul, ← add_smul, heq] at hc
  have hlt := add_lt_add (mul_lt_mul_of_pos_left hj hr) (mul_lt_mul_of_pos_left ht hs)
  rw [← add_mul,he,one_mul] at hlt
  exact hlt.not_ge hu

/-- A single integer k traps every displacement (T v,b) with T > L
between b = (k+1)T - L and b = kT + L. -/
theorem uniform_shear (hK : Convex ℝ K) (hl : 0 < L) (hL : x ∈ level K L)
    (hd : liftBound K v L) (hJ : L < J) (ha : (J • v,a) ∈ K - K) :
    ∃ k : ℤ, ∀ T : ℝ, L < T → ∀ b : ℝ, (T • v,b) ∈ K - K →
      (T*(k+1)-L ≤ b ∧ b ≤ T*k+L) := by
  obtain ⟨k,hk⟩ := common_shear hK hl hL hd hJ ha
  obtain ⟨h1,h2⟩ := hk _ ha
  refine ⟨k,fun T ht b hb => ⟨?_,?_⟩⟩
  · have h : T*k ≤ b :=
      le_of_not_gt (fun bad => no_crossing hK hd ht hJ hb ha k bad (by linarith))
    have g := integer_gap hK hl hL hd hb k
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at g
    linarith
  · have h : b ≤ T*((k+1:ℤ):ℝ) :=
      le_of_not_gt (fun bad => no_crossing hK hd hJ ht ha hb (k+1)
        (by rw [Int.cast_add,Int.cast_one]; linarith) bad)
    have g := integer_gap hK hl hL hd hb (k+1)
    rw [abs_of_nonneg (sub_nonneg.mpr h),Int.cast_add,Int.cast_one] at g
    linarith

end Hollow.Chord

assert_kernel_only Hollow.Chord.uniform_shear
#print axioms Hollow.Chord.uniform_shear
