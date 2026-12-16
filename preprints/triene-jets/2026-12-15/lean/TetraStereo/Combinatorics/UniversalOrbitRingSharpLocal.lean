import TetraStereo.Combinatorics.UniversalOrbitRingGraphDouble

/-! # A distance criterion forcing obtuse angles at every bond junction

The chain is bipartite, hence two different neighbors are nonbonded.
The nonbonded lower bounds exceed the sum of the two squared incident
bond lengths. This controls an entire continuum of points on each arm.
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
open HexagonStrip
open scoped InnerProductSpace
noncomputable section
variable {n : ℕ} {a b c : Address n}

/-- A two-coloring of the whole chain. Every junction joins colors zero and one. -/
def color (a : Address n) : ℕ :=
  if a.2.val < 24 then a.2.val % 2 else (host a.2 + 1) % 2

theorem different (h : bond a b ≠ 0) : color a ≠ color b := by
  let f (i : Fin 66) := if i.val < 24 then i.val % 2 else (host i + 1) % 2
  have local_color : ∀ i j : Fin 66, Triple.order i j ≠ 0 → f i ≠ f j := by decide +kernel
  obtain ⟨ha,hb,_⟩ := endpoints h
  by_cases k : a.1 = b.1
  · simp [bond,ha,hb,forward,k] at h
    exact local_color _ _ h
  rw [off_block k ha hb] at h
  unfold forward at h
  split_ifs at h <;> unfold color <;> split_ifs <;> omega

theorem triangle_free (ab : bond a b ≠ 0) (ac : bond a c ≠ 0) : bond b c = 0 := by
  have bound (x : Address n) : color x < 2 := by unfold color; split <;> omega
  by_contra k
  have p := different ab
  have q := different ac
  have r := different k
  have u := bound a
  have v := bound b
  have w := bound c
  omega

theorem center_carbon (ab : bond a b ≠ 0) (ac : bond a c ≠ 0) (bc : b ≠ c) :
    a.2.val < 24 := by
  have s := Finset.sum_le_sum_of_subset_of_nonneg
    (f := bond a) (Finset.subset_univ ({b,c} : Finset (Address n))) (by intros; omega)
  rw [Finset.sum_pair bc,valence (endpoints ab).1] at s
  split at s <;> omega

theorem nonbonded (ha : Present a) (hb : Present b) (ne : a ≠ b) (h : bond a b = 0) :
    4 * (weight a + weight b) + 1/2 ≤ dist (point a) (point b)^2 := by
  have u := (clearance ha hb ne).1
  rw [h] at u
  apply le_trans _ (pow_le_pow_left₀ (by positivity) u 2)
  unfold limits weight
  split_ifs <;> norm_num <;> omega

theorem obtuse (ab : bond a b ≠ 0) (ac : bond a c ≠ 0) (bc : b ≠ c) :
    1/4 ≤ ⟪point b - point a,point a - point c⟫_ℝ := by
  have ba := (bonded_length (a := b) (b := a) (by rw [comm]; exact ab)).2
  have ca := (bonded_length (a := c) (b := a) (by rw [comm]; exact ac)).2
  have u := nonbonded (endpoints ab).2.1 (endpoints ac).2.1 bc (triangle_free ab ac)
  rw [dist_comm] at ca
  rw [dist_eq_norm] at ba ca u
  rw [show point b - point c = (point b-point a) + (point a-point c) by abel,
    norm_add_sq_real] at u
  linarith only [ba,ca,u]

assert_kernel_only different
assert_kernel_only triangle_free
assert_kernel_only center_carbon
assert_kernel_only nonbonded
assert_kernel_only obtuse
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
