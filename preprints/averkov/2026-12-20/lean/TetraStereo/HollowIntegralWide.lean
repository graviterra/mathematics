import TetraStereo.HollowIntegralDescent

/-!
# The integral branch of the wide projection law

The data for the flag are independent of any assumption that an image
is small. The two scalar interfaces Chord3 and Chord4 represent the
remaining geometric input at low ranks. This is not a realization of
those interfaces by actual convex sets.
-/

namespace Hollow.Integral

/-- At u=1, the minimum image masses are normalized volumes. V i is
ordinary volume in the specific flag obtained by longest lattice chords.
The hypotheses apply to hollow translates at the indicated test scales. -/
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
  torus : ∀ i, 4 ≤ i → i ≤ X.d → ∀ T : ℝ, J i ≤ T →
    ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ μ i*T → (j : ℝ)*V i ≤ T^i
  planar : X.d = 2 → X.mass 1 < 3
  three : 3 ≤ X.d → 3 ≤ X.mass 1 → 7 ≤ X.mass 2 →
    ∀ s : ℝ, 3/5 < s → s ≤ 1 → s ≤ μ 3 → Chord3 (s^3*V 3) s (21/16)
  four : 4 ≤ X.d → 3 ≤ X.mass 1 → 7 ≤ X.mass 2 → 43 ≤ X.mass 3 →
    ∀ t : ℝ, 99/100 ≤ t → t ≤ 1 → t ≤ μ 4 → Chord4 (t^4*V 4)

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

theorem high_tail (u : X.u = 1) (big : X.large) (hd : 5 ≤ X.d)
    (fail : ∀ i, 2 ≤ i → i < X.d → ¬ X.small i) : Tail X.d V J μ := by
  refine ⟨h.hollow,?_,fun i hi => h.pos i (by omega), h.diameter,
    fun i hi => h.drop i (by omega), h.length, fun i hi => h.volume i (by omega),?_⟩
  · intro i hi le
    rcases eq_or_lt_of_le le with e | l
    · rw [e]; exact h.top u big
    refine le_trans ?_ (h.projected u (by omega) l (fail _ (by omega) l)).le
    have id : f 1 i = f 1 (i-1)*(f 1 (i-1)+1) := by
      exact (congrArg (f 1) (show i=i-1+1 by omega)).trans (f.eq_2 _ _)
    rw [id]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) (f 1 (i-1))]
  · intro jl m
    have z := h.torus 5 (by decide) hd 12 jl 11 (by decide) (by norm_num; exact m)
    norm_num at z ⊢
    exact z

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
  have q := h.three hd wide p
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
    rw [one_pow,one_mul] at z
    norm_num [f,Nat.factorial] at ht
    linarith only [ht,rank_four z]
  have y : 75 < V 4 := by
    have z := h.projected u (by decide) h5 (fail 4 (by decide) h5)
    norm_num [f,Nat.factorial] at z
    linarith only [z]
  have base : 43/6 ≤ V 3 := by
    have z := h.image 3 (by decide) h4
    norm_num [Nat.factorial] at z
    have r' : (43:ℝ) ≤ X.mass 3 := by exact_mod_cast r
    linarith only [z,r']
  have w : Window (V 4) (J 4) (μ 4) (μ 3) (V 3) :=
    ⟨h.pos 4 le_rfl h4,base,h.volume 4 le_rfl h4,h.drop 4 le_rfl h4,h.torus 4 le_rfl h4,q⟩
  exact (h.high_tail u big h5 fail).descent h5 y w
    (fun m => t _ le_rfl (by norm_num) m.le)

end Flag

end Hollow.Integral

assert_kernel_only Hollow.Integral.Flag.jump
assert_kernel_only Hollow.Integral.Flag.top
assert_kernel_only Hollow.Integral.Flag.projected
assert_kernel_only Hollow.Integral.Flag.high_tail
assert_kernel_only Hollow.Integral.Flag.wide
#print axioms Hollow.Integral.Flag.wide
