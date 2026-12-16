import TetraStereo.Combinatorics.LeapGapPair

/-!
# A common rational test for the whole comparison search

The search ranges over both poles, all pairs of row planes,
and each row paired with its auxiliary plane. Its definition is
purely algebraic. Its geometric interpretation is not needed here.
-/
namespace TetraStereo.Combinatorics.Gap
noncomputable section

def Candidate (xs : List Plane) (p : Pair) : Prop :=
  p.f ∈ xs ∧ (p.j ∈ xs ∨ p.j = p.f.helper) ∧ 0 < p.D

def Search (xs : List Plane) (e : ℝ) : Prop :=
  (∃ s, ∀ a ∈ xs, 0 ≤ Plane.pole a s e) ∨
  ∃ p, Candidate xs p ∧ 0 ≤ p.nested e ∧
    ∃ s, ∀ a ∈ xs, 0 ≤ (p.test s a).result e

def RowsBounded (xs : List Plane) (H : ℝ) :=
  1 ≤ H ∧ ∀ a ∈ xs, Plane.Bounded a H

variable {xs : List Plane} {H e t : ℝ}

theorem Candidate.bounded {p : Pair} (hp : Candidate xs p) (h : RowsBounded xs H) :
    p.Bounded H := by
  have ha := h.2 _ hp.1
  refine ⟨ha,?_⟩
  rcases hp.2.1 with hj | hj
  · exact h.2 _ hj
  rw [hj]
  exact ha.helper h.1

/-- Every passing pole or plane-pair index and the selected branch
survive the change in tightening. No count of rows enters the bound. -/
theorem preserve (h : RowsBounded xs H) (i : Inside (scale H) e t) :
    ((∀ s, (∀ a ∈ xs, 0 ≤ Plane.pole a s e) ↔ (∀ a ∈ xs, 0 ≤ Plane.pole a s t)) ∧
      ∀ p, Candidate xs p → Same (p.nested e) (p.nested t) ∧
        (0 ≤ p.nested e → ∀ s, ∀ a ∈ xs,
          Same ((p.test s a).result e) ((p.test s a).result t))) := by
  constructor
  · intro s
    exact forall_congr' fun a => forall_congr' fun ha =>
      ((h.2 a ha).pole h.1 i s).nonneg
  intro p hp
  have b := hp.bounded h
  exact ⟨b.nested i h.1,fun hit s a ha => b.row i h.1 s (h.2 a ha) hit⟩

theorem search_iff (h : RowsBounded xs H) (i : Inside (scale H) e t) :
    Search xs e ↔ Search xs t := by
  obtain ⟨poles,pairs⟩ := preserve h i
  constructor
  · rintro (⟨s,pass⟩ | ⟨p,hp,hit,s,pass⟩)
    · exact Or.inl ⟨s,(poles s).mp pass⟩
    obtain ⟨k,u⟩ := pairs p hp
    exact Or.inr ⟨p,hp,k.nonneg.mp hit,s,fun a ha => (u hit s a ha).nonneg.mp (pass a ha)⟩
  rintro (⟨s,pass⟩ | ⟨p,hp,hit,s,pass⟩)
  · exact Or.inl ⟨s,(poles s).mpr pass⟩
  obtain ⟨k,u⟩ := pairs p hp
  have ht := k.nonneg.mpr hit
  exact Or.inr ⟨p,hp,ht,s,fun a ha => (u ht s a ha).nonneg.mpr (pass a ha)⟩

/-- The exact rational from the integer height. -/
def epsilon (H : ℕ) : ℚ := 1 / (2 * (4096 * (32*(H:ℚ)^4)^16))

theorem epsilon_eq (H : ℕ) :
    (epsilon H:ℝ) = 1 / (2 * budget (scale (H:ℝ))) := by
  unfold epsilon budget scale
  push_cast
  rfl

theorem epsilon_bounds {N : ℕ} (hn : 1 ≤ (N:ℝ)) :
    0 < (epsilon N:ℝ) ∧ (epsilon N:ℝ) < 1 / budget (scale (N:ℝ)) := by
  have b := zero_lt_one.trans_le (budget_ge (scale_ge hn))
  rw [epsilon_eq]
  exact ⟨one_div_pos.mpr (by positivity),one_div_lt_one_div_of_lt b (by linarith)⟩

/-- Unconditional statement for the algebraic search. -/
theorem at_epsilon {N : ℕ} (h : RowsBounded xs N) (hp : 0 < e)
    (he : e < 1 / budget (scale N)) : Search xs e ↔ Search xs (epsilon N) :=
  search_iff h ⟨scale_ge h.1,hp,he,(epsilon_bounds h.1).1,(epsilon_bounds h.1).2⟩

assert_kernel_only preserve
assert_kernel_only search_iff
assert_kernel_only epsilon_eq
assert_kernel_only epsilon_bounds
assert_kernel_only at_epsilon
end
end TetraStereo.Combinatorics.Gap
