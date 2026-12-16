import TetraStereo.Combinatorics.LeapCodeShape

/-!
# A single damaged pair

Read one available orientation per surviving balanced cut plus each of
the two oversized rows. At the first loss this recovers the original
length. Only the two common primes lose distance.
-/

namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode

open Finset Nat

variable {n q u v p r : ℕ} {W B C : Finset ℕ} {F : Finset (Finset ℕ)}

def bit (B : Finset ℕ) (p r : ℕ) := if p ∈ B ↔ r ∈ B then 0 else 1

theorem dist_insert (p r : ℕ) (absent : B ∉ F) :
    dist (insert B F) p r = dist F p r + bit B p r := by
  have no : B ∉ diff F p r := fun x => absent (mem_filter.mp x).1
  unfold bit dist diff
  rw [filter_insert]
  by_cases e : p ∈ B ↔ r ∈ B
  · simp [e]
  rw [if_pos e,if_neg e]
  exact card_insert_of_notMem no

private theorem replace_v (t : B ∪ C = W) (vb : v ∈ B) (vc : v ∈ C) (hr : r ∈ W)
    (ne : v ≠ r) :
    bit (B.erase v) v r + bit (C.erase v) v r =
      bit B v r + bit C v r + (if r ∈ B ∩ C then 2 else 0) := by
  rw [← t] at hr
  rcases mem_union.mp hr with b|c
  · by_cases e : r ∈ C <;> simp [bit,ne.symm,vb,vc,b,e]
  by_cases e : r ∈ B <;> simp [bit,ne.symm,vb,vc,c,e]

theorem replace_bits (t : B ∪ C = W) (_uv : u ≠ v) (m : B ∩ C = {u,v})
    (hp : p ∈ W) (hr : r ∈ W) (ne : p ≠ r) :
    bit (B.erase v) p r + bit (C.erase v) p r =
      bit B p r + bit C p r + (if p ∈ B ∩ C ∧ r ∈ B ∩ C then 2 else 0) := by
  obtain ⟨vb,vc⟩ := mem_inter.mp (show v ∈ B ∩ C by rw [m]; simp)
  by_cases e : p = v
  · subst p
    simpa only [show v ∈ B ∩ C from mem_inter.mpr ⟨vb,vc⟩,true_and] using
      replace_v t vb vc hr ne
  by_cases f : r = v
  · subst r
    have symm (A : Finset ℕ) : bit A p v = bit A v p := by unfold bit; simp only [iff_comm]
    rw [symm,symm,symm,symm]
    simpa only [show v ∈ B ∩ C from mem_inter.mpr ⟨vb,vc⟩,and_true] using
      replace_v t vb vc hp ne.symm
  have no : ¬ (p ∈ B ∩ C ∧ r ∈ B ∩ C) := by
    rw [m]
    simp only [mem_insert,mem_singleton,e,f,or_false]
    exact fun a => ne (a.1.trans a.2.symm)
  simp only [if_neg no,Nat.add_zero,bit,mem_erase,ne_eq,e,f,not_false_eq_true,true_and]

/-- The anchor is one of the two common primes. Its choice only orients the cuts. -/
theorem pair_damage (pos : 1 < q) (w : W.card = 2*q) (b : B.card = q+1)
    (c : C.card = q+1) (t : B ∪ C = W) (uv : u ≠ v) (m : B ∩ C = {u,v}) :
    let R := cuts W q (pairRows W q B C) u
    let E := insert B (insert C R)
    R.card + 2 = (2*q-1).choose (q-1) ∧ E.card = (2*q-1).choose (q-1) ∧
    ∀ p ∈ W, ∀ r ∈ W, p ≠ r →
      dist E p r + (if p ∈ B ∩ C ∧ r ∈ B ∩ C then 2 else 0) = (2*q-2).choose (q-1) := by
  let R := cuts W q (pairRows W q B C) u
  obtain ⟨eq,ne,nb,nc⟩ := lost_pair pos w b c t uv m
  have hu : u ∈ W := by
    rw [← t]
    exact mem_union_left _ (mem_inter.mp (show u ∈ B ∩ C by rw [m]; simp)).1
  have no : B.erase v ∉ insert (C.erase v) R := fun h => (mem_insert.mp h).elim ne nb
  have small {A : Finset ℕ} (a : A ∈ R) : A.card = q :=
    (mem_powersetCard.mp (mem_filter.mp a).1).2
  have bc : B ≠ C := by
    intro same
    rw [same,union_idempotent] at t
    rw [t,w] at c
    omega
  have nB : B ∉ insert C R := fun h => (mem_insert.mp h).elim bc (fun e => by
    have := small e; omega)
  have nC : C ∉ R := fun h => by have := small h; omega
  have len := full_length (by omega : 0 < q) hu
  rw [eq,card_insert_of_notMem no,card_insert_of_notMem nc,w] at len
  refine ⟨len,?_,?_⟩
  · rw [card_insert_of_notMem nB,card_insert_of_notMem nC]
    exact len
  intro p hp r hr neq
  have d := full_distance w hu hp hr neq
  rw [eq,dist_insert p r no,dist_insert p r nc] at d
  rw [dist_insert p r nB,dist_insert p r nC]
  have := replace_bits t uv m hp hr neq
  unfold R
  omega

theorem first_loss_distance [NeZero n] (hn : 3 ≤ n) (w : n.primeFactors.card = 2*q)
    (pos : 2 < q) {S : Finset ℕ} (h : MinimalFailure n q S)
    (near : n.primeFactors.card.choose q ≤ S.card + 2*q)
    (loss : ¬ Complete n.primeFactors q (S.image (missed n))) :
    ∃ B ∈ S.image (missed n), ∃ C ∈ S.image (missed n),
      B.card = q+1 ∧ C.card = q+1 ∧ ∃ u v, u ≠ v ∧ B ∩ C = {u,v} ∧
      let R := cuts n.primeFactors q (S.image (missed n)) u
      let E := insert B (insert C R)
      R.card + 2 = (2*q-1).choose (q-1) ∧ E.card = (2*q-1).choose (q-1) ∧
      ∀ p ∈ n.primeFactors, ∀ r ∈ n.primeFactors, p ≠ r →
        dist E p r + (if p ∈ B ∩ C ∧ r ∈ B ∩ C then 2 else 0) = (2*q-2).choose (q-1) := by
  obtain ⟨B,C,b,c,t,eq⟩ := loss_shape hn w pos h near loss
  obtain ⟨u,v,uv,m⟩ := card_eq_two.mp (meet_two w b c t)
  rw [eq]
  exact ⟨B,mem_insert_self _ _,C,mem_insert_of_mem (mem_insert_self _ _),b,c,u,v,uv,m,
    pair_damage (by omega) w b c t uv m⟩

assert_kernel_only dist_insert
assert_kernel_only replace_bits
assert_kernel_only pair_damage
assert_kernel_only first_loss_distance

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands.UnitRing.Nerve.LeapCode
