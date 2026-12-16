import TetraStereo.Combinatorics.UniversalOrbitRingDistance

/-! # Vertex weights for straight-bond clearance

The weights, in Å², are chosen above a quarter of the largest squared
incident bond length, yet any squared distance between distinct atoms
exceeds the sum of their weights by at least 1/4 Å².
-/
namespace TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
noncomputable section

variable {n : ℕ} {a b : Address n}

def weight (a : Address n) : ℝ := if a.2.val < 24 then 61/100 else 61/200

theorem endpoints (h : bond a b ≠ 0) : Present a ∧ Present b ∧ a ≠ b := by
  have k : Present a ∧ Present b := by
    by_contra t
    exact h (if_neg t)
  exact ⟨k.1,k.2,fun e => h (e ▸ no_loop b)⟩

private theorem double_carbon (e : bond a b = 2) : a.2.val < 24 := by
  have c : ∀ i j : Fin 66, Triple.order i j = 2 → i.val < 24 := by decide +kernel
  have ⟨ha,hb,_⟩ := endpoints (a := a) (b := b) (by omega)
  by_cases k : a.1 = b.1
  · obtain ⟨u,i⟩ := a
    obtain ⟨v,j⟩ := b
    change u = v at k
    subst v
    rw [same_bond ha hb] at e
    exact c i j e
  rw [off_block k ha hb] at e
  unfold forward at e
  split_ifs at e <;> omega

theorem bonded_length (h : bond a b ≠ 0) :
    dist (point a) (point b) ≤ 156/100 ∧ dist (point a) (point b)^2/4 ≤ weight a := by
  obtain ⟨ha,hb,ne⟩ := endpoints h
  have u := (clearance ha hb ne).2
  have d : dist (point a) (point b) ≤ if a.2.val < 24 then 156/100 else 110/100 := by
    by_cases e : bond a b = 2
    · rw [if_pos (double_carbon e)]
      simp [limits,e] at u
      linarith
    have one : bond a b = 1 := by
      have k : ∀ i j : Fin 66, Triple.order i j ≤ 2 := by decide +kernel
      have le : bond a b ≤ 2 := by
        unfold bond
        rw [if_pos ⟨ha,hb⟩]
        split
        · rename_i he
          have q := k a.2 b.2
          simp [forward,he]
          exact q
        unfold forward
        split_ifs <;> omega
      omega
    simp only [limits,one,show (1:ℕ) ≠ 2 by decide,if_false,if_true] at u
    split_ifs at u ⊢ <;> norm_num at u <;> first | omega | linarith
  unfold weight
  split_ifs at d ⊢ <;> constructor <;> nlinarith [dist_nonneg (x := point a) (y := point b)]

theorem endpoint_gap (ha : Present a) (hb : Present b) (ne : a ≠ b) :
    1/4 + weight a + weight b ≤ dist (point a) (point b)^2 := by
  have c := (clearance ha hb ne).1
  apply le_trans _ (pow_le_pow_left₀ (by positivity) c 2)
  unfold limits weight
  split_ifs <;> norm_num
  omega

assert_kernel_only endpoints
assert_kernel_only bonded_length
assert_kernel_only endpoint_gap
end
end TetraStereo.Combinatorics.Universal.Patch.Fiber.Conic.Triple.Chain
