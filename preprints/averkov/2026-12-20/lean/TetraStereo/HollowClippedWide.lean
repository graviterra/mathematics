import TetraStereo.HollowClippedLevels

/-! # A finite-support proof of the integral wide projection implication

This is the arithmetic implication for a flag of longest-chord images.
The geometric inputs still to be realized in Lean are given by the Flag
fields and the Levels and Levels4 fields. In particular the proof uses
only the two-reflection torus test, independently of the ambient rank.
The scales μ can be chosen by starting at one and subtracting the
reciprocal of the diameter at each step. -/

namespace Hollow.Integral.Clipped

structure Flag (X : Data) (V J μ : ℕ → ℝ) : Prop where
  whole : (X.mass X.d : ℝ) = (X.d.factorial : ℝ)*V X.d
  image : ∀ i, 2 ≤ i → i < X.d → (X.mass i : ℝ) ≤ (i.factorial : ℝ)*V i
  grid : ∀ i, 2 ≤ i → i < X.d → ∃ k : ℕ, X.mass i = k
  hollow : 1 ≤ μ X.d
  pos : ∀ i, 4 ≤ i → i ≤ X.d → 0 < J i
  diameter : ∀ i, 5 ≤ i → i ≤ X.d → V i ≤ J i ^ i
  drop : ∀ i, 4 ≤ i → i ≤ X.d → μ i ≤ μ (i-1) + 1/J i
  length : ∀ i, 5 ≤ i → i ≤ X.d → J (i-1) ≤ 2*J i
  volume : ∀ i, 4 ≤ i → i ≤ X.d → V i ≤ J i * V (i-1)
  unit : 4 ≤ X.d → μ 4 ≤ 1
  planar : X.d = 2 → X.mass 1 < 3
  three : 3 ≤ X.d → 3 ≤ X.mass 1 → 7 ≤ X.mass 2 →
    ∀ s : ℝ, 3/5 < s → s ≤ 1 → s ≤ μ 3 → ∃ R : ℝ, Levels (s^3*V 3) s R
  four : 4 ≤ X.d → 3 ≤ X.mass 1 → 7 ≤ X.mass 2 → 43 ≤ X.mass 3 →
    ∀ m : ℝ, 84/100 ≤ m → m ≤ 1 → m ≤ μ 4 → Levels4 (V 4) (J 4) m

namespace Flag

variable {X : Data} {V J μ : ℕ → ℝ} (h : Flag X V J μ)
include h

theorem jump {i : ℕ} (u : X.u = 1) (hi : 2 ≤ i) (li : i < X.d) (fail : ¬ X.small i) :
    ((f 1 i + 1 : ℕ) : ℚ) ≤ X.mass i := by
  obtain ⟨k,hk⟩ := h.grid i hi li
  unfold Data.small at fail
  rw [u,hk] at fail
  have gt : f 1 i < k := by exact_mod_cast lt_of_not_ge fail
  rw [hk]
  exact_mod_cast Nat.succ_le_of_lt gt

theorem top (u : X.u = 1) (big : X.large) :
    (f 1 (X.d-1) : ℝ)^2 ≤ (X.d.factorial : ℝ)*V X.d := by
  rw [← h.whole]
  unfold Data.large Data.target at big
  rw [u] at big
  exact_mod_cast big

theorem projected {i : ℕ} (u : X.u = 1) (hi : 2 ≤ i) (li : i < X.d)
    (fail : ¬ X.small i) : (f 1 i : ℝ) < (i.factorial : ℝ)*V i := by
  unfold Data.small at fail
  rw [u] at fail
  exact lt_of_lt_of_le (by exact_mod_cast lt_of_not_ge fail) (h.image i hi li)

theorem high_tail (u : X.u = 1) (big : X.large)
    (fail : ∀ i, 2 ≤ i → i < X.d → ¬ X.small i) : Tail X.d V J μ := by
  refine ⟨h.hollow,?_,fun i hi => h.pos i (by omega), h.diameter,
    fun i hi => h.drop i (by omega), h.length, fun i hi => h.volume i (by omega)⟩
  · intro i hi le
    rcases eq_or_lt_of_le le with e | l
    · rw [e]; exact h.top u big
    refine le_trans ?_ (h.projected u (by omega) l (fail _ (by omega) l)).le
    have id : f 1 i = f 1 (i-1)*(f 1 (i-1)+1) := by
      exact (congrArg (f 1) (show i=i-1+1 by omega)).trans (f.eq_2 _ _)
    rw [id]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (f 1 (i-1))]

/-- The conclusion is at least rank two, stronger than the rank-one
lower bound in the general restart law. -/
theorem wide (u : X.u = 1) (dim : 2 ≤ X.d) (big : X.large) (wide : ¬ X.narrow) :
    ∃ i, 2 ≤ i ∧ i < X.d ∧ X.small i := by
  by_contra! fail
  unfold Data.narrow at wide
  rw [u] at wide
  norm_num at wide
  have ht := h.top u big
  have hd : 3 ≤ X.d := by
    by_contra! e
    exact (h.planar (by omega)).not_ge wide
  have p : 7 ≤ X.mass 2 := by
    have z := h.jump u (by decide) hd (fail 2 le_rfl hd)
    norm_num [f] at z
    exact z
  have q (s : ℝ) (sl : 3/5 < s) (sh : s ≤ 1) (test : s ≤ μ 3) :
      Chord3 (s^3*V 3) s (21/16) := by
    obtain ⟨R,lev⟩ := h.three hd wide p s sl sh test
    exact (lev.slice sl).coarse sl sh
  rcases eq_or_lt_of_le hd with e | h4
  · have m := h.hollow
    rw [← e] at m ht
    have z := q 1 (by norm_num) le_rfl m
    rw [one_pow,one_mul] at z
    norm_num [f,Nat.factorial] at ht
    linarith only [ht,rank_three _ z]
  have r : 43 ≤ X.mass 3 := by
    have z := h.jump u (by decide) h4 (fail 3 (by decide) h4)
    norm_num [f] at z
    exact z
  have t := h.four h4 wide p r
  rcases eq_or_lt_of_le (show 4 ≤ X.d from h4) with e | h5
  · have m := h.hollow
    rw [← e] at m ht
    have z := t 1 (by norm_num) le_rfl m
    have b := z.at_scale.final (h.pos 4 le_rfl h4) (by norm_num)
    rw [one_pow,one_mul] at b
    norm_num [f,Nat.factorial] at ht
    linarith only [ht,Clipped.four b]
  have y : 75 < V 4 := by
    have z := h.projected u (by decide) h5 (fail 4 (by decide) h5)
    norm_num [f,Nat.factorial] at z
    linarith only [z]
  have base : 43/6 ≤ V 3 := by
    have z := h.image 3 (by decide) h4
    norm_num [Nat.factorial] at z
    have r' : (43:ℝ) ≤ X.mass 3 := by exact_mod_cast r
    linarith only [z,r']
  have ceiling : μ 4 - 1/J 4 < 93/100 := by
    by_contra! e
    have step : μ 4 ≤ μ 3 + 1/J 4 := h.drop 4 le_rfl h4
    have z := q (93/100) (by norm_num) (by norm_num) (by linarith only [e,step])
    have b : (93/100)^3 * V 3 < (93/100)^3 * (43/6) :=
      three_bound z (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    linarith only [b,base]
  exact descent (h.high_tail u big fail) h5 y (h.pos 4 le_rfl h4) ceiling
    (fun m ml mh test => (t m ml mh test).at_scale) (h.unit h4)

end Flag
end Hollow.Integral.Clipped

assert_kernel_only Hollow.Integral.Clipped.Flag.jump
assert_kernel_only Hollow.Integral.Clipped.Flag.top
assert_kernel_only Hollow.Integral.Clipped.Flag.projected
assert_kernel_only Hollow.Integral.Clipped.Flag.high_tail
assert_kernel_only Hollow.Integral.Clipped.Flag.wide
#print axioms Hollow.Integral.Clipped.Flag.wide
