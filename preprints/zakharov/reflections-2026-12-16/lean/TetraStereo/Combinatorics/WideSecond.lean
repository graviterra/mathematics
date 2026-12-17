import TetraStereo.Combinatorics.WideMedian

/-!
# A two-direction test on a projected segment

If a patch projects to a line and the middle level has more than twice
the population bound after one local gain, it forces two independent
bounded directions beyond the base.
-/
namespace Zakharov.Family
open Finset Filter Specialize
open scoped Classical
variable {k e n : ℕ}

def TwoGain {d : ℕ} (f : Family d n) (b : Fin k → Row (Fin n)) (I : Support (Fin n)) :=
  ∃ r u, f.data I r ∧ f.data I u ∧ ¬ Span (layers b) I r ∧ ¬ Span (extra (layers b) r) I u

theorem Base.second {f : Family (k+1+e) n} (B : Base f k) (st : Stabilizes e)
    (I : Support (Fin n)) [DecidablePred I] (x : Row (Fin n))
    (linear : ∀ l, ∃ a c : ℤ, ∀ i, I i → B.b l i = a*x i+c)
    {a t : Fin n} (ha : I a) (ht : I t) (ea : x a = 0) (et : x t = 2)
    (large : 2 * L e < #(univ.filter fun i => I i ∧ x i = 1)) : f.TwoGain B.b I := by
  let S := univ.filter fun i => I i ∧ x i = 1
  obtain ⟨m,hms⟩ : S.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) large)
  have mem (u) (hu : u ∈ S) : I u ∧ x u = 1 := (mem_filter.mp hu).2
  obtain ⟨hm,em⟩ := mem _ hms
  obtain ⟨r,hr,hg⟩ := f.gain_line B.b I x linear
    ⟨a,m,t,ha,hm,ht,by omega,by omega⟩
  have ng := outside hg
  have bound : #S ≤ L e * #(S.image r) := by
    refine card_le_mul_card_image S _ fun z _ => recurs_le st
      (B.local_fiber hr ng _ ?_ (fun l => B.b l m) z ?_ ?_)
    · exact fun i hi => (mem _ (mem_filter.mp hi).1).1
    · intro i hi l
      obtain ⟨hp,ep⟩ := mem _ (mem_filter.mp hi).1
      obtain ⟨w,c,hw⟩ := linear l
      change B.b l i = B.b l m
      rw [hw i hp,hw m hm,ep,em]
    · exact fun i hi => (mem_filter.mp hi).2
  obtain ⟨i,hi,hlo⟩ := S.exists_min_image r ⟨m,hms⟩
  obtain ⟨l,hl,hhi⟩ := S.exists_max_image r ⟨m,hms⟩
  obtain ⟨j,hj,hij,hjl⟩ : ∃ j ∈ S, r i < r j ∧ r j < r l := by
    by_contra! h
    have sub : S.image r ⊆ {r i,r l} := by
      intro y hy
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hy
      simp only [mem_insert,mem_singleton]
      have := hlo u hu
      have := hhi u hu
      have := h u hu
      omega
    have le : #(S.image r) ≤ 2 := (card_le_card sub).trans (card_insert_le _ _)
    apply large.not_ge
    simpa only [mul_comm 2] using bound.trans (Nat.mul_le_mul_left (L e) le)
  obtain ⟨u,hu,nu⟩ := f.gain_middle B.b I x r linear ha ht (mem i hi).1
    (mem j hj).1 (mem l hl).1 ea et (mem i hi).2 (mem j hj).2 (mem l hl).2 hij hjl
  exact ⟨r,u,hr,hu,ng,nu⟩

theorem Base.nine {f : Family (k+1+2) n} (B : Base f k)
    (I : Support (Fin n)) [DecidablePred I] (x : Row (Fin n))
    (linear : ∀ l, ∃ a c : ℤ, ∀ i, I i → B.b l i = a*x i+c)
    {a t : Fin n} (ha : I a) (ht : I t) (ea : x a = 0) (et : x t = 2)
    (large : 9 ≤ #(univ.filter fun i => I i ∧ x i = 1)) : f.TwoGain B.b I :=
  B.second stable_two I x linear ha ht ea et (by rw [L_two]; exact large)

assert_kernel_only Base.second
assert_kernel_only Base.nine
end Zakharov.Family
