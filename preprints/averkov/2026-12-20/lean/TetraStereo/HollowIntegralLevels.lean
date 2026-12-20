import TetraStereo.HollowIntegralWide

/-!
# Deriving the three-dimensional chord interface

B and E are the planar projection and the unit-chord area. The inputs
here are the hollow planar area bound, the torus test at 9/4, and
the general supporting-line estimates LTTZ (3.3) and (3.4). This
separates the actual inputs from the rank-three numerical reductions.
-/

namespace Hollow.Integral

structure Levels (V s g : ℝ) : Prop where
  data : ∃ j B E : ℝ,
    (j ≤ 9/4 → 2*V ≤ (9/4)^3) ∧
    (81/40)*(g*s)^2 ≤ B ∧
    (1 < j → ∀ v : ℝ, 1 < v → v ≤ 2 → v*j ≤ 3*s*(j-1) →
      2*(v-1)*E ≤ v^2) ∧
    (1 < j → V ≤ E*j ∨ 3*(j-1)^2*V ≤ E*j^3) ∧
    (1 < j → ∀ A : ℝ, 0 < A → E ≤ A →
      ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1/(j-1) ∧ B ≤ A*(1+c)^2 ∧ 3*V*c ≤ A*(1+c)^3)

theorem Levels.chord {V s g : ℝ} (h : Levels V s g) (sp : 3/5 < s) :
    Chord3 V s g := by
  obtain ⟨j,B,E,torus,area,flat,volume,line⟩ := h.data
  refine ⟨j,torus,?_,?_⟩
  · intro jl low
    have jp : 0 < j := by linarith
    have den : 0 < (3*s-1)*j-3*s := by
      linarith only [sp, mul_nonneg (show 0 ≤ 3*s-1 by linarith) (sub_nonneg.mpr jl)]
    have v1 : 1 < 3*s*(j-1)/j := by rw [lt_div_iff₀ jp]; linarith only [den]
    have v2 : 3*s*(j-1)/j ≤ 2 := by rw [div_le_iff₀ jp]; linarith only [low,jl]
    have bound := flat (by linarith) _ v1 v2 (le_of_eq (div_mul_cancel₀ _ jp.ne'))
    field_simp at bound
    rcases volume (by linarith) with p | p
    · left
      linarith only [bound, mul_le_mul_of_nonneg_left p den.le]
    · right
      apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (show 0 < j-1 by linarith))).mp
      linarith only [mul_le_mul_of_nonneg_left bound (sq_nonneg j),
        mul_le_mul_of_nonneg_left p den.le]
  · intro high
    have jl : 1 < j := by
      by_contra! e
      linarith only [high,mul_le_mul_of_nonneg_right e (sub_nonneg.mpr sp.le)]
    have bound := flat jl (9/5) (by norm_num) (by norm_num) (by linarith only [high])
    obtain ⟨c,cz,cj,cb,cv⟩ := line jl (81/40) (by norm_num) (by linarith only [bound])
    exact ⟨c,cz,cj,by linarith only [area,cb],by linarith only [cv]⟩

end Hollow.Integral

assert_kernel_only Hollow.Integral.Levels.chord
#print axioms Hollow.Integral.Levels.chord
