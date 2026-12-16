import TetraStereo.Combinatorics.LeapReturnEdge

/-! # Exactly what all gate answers remember about a composite period -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic
open Finset Defect
variable {n r s p t : ℕ} [NeZero n] {w v : ZMod n → Bool}

def split (n t : ℕ) := n.primeFactors.filter (fun p => p ∣ t+1)

omit [NeZero n] in
theorem split_mem (hp : p ∈ n.primeFactors) : p ∈ split n t ↔ p ∣ t+1 :=
  by simp [split,hp]

theorem assigned (h : Mixed w) (A : Finset ℕ) (ha : A ⊆ n.primeFactors) :
    ∃ t < n, Gate w (t+1) ∧ split n t = A := by
  obtain ⟨u,⟨b,g,k⟩,_⟩ := one_question_one_tick h A ha
  refine ⟨u,b,g,?_⟩
  ext p
  by_cases hp : p ∈ n.primeFactors
  · exact (split_mem hp).trans (k p hp).symm
  simp [split,hp,show p ∉ A from fun j => hp (ha j)]

theorem support_test (d : r ∣ n) (k : n ∣ t*(t+1)) :
    r ∣ t+1 ↔ r.primeFactors ⊆ split n t := by
  have sub := Nat.primeFactors_mono d (NeZero.ne n)
  refine ⟨fun h p hp => (split_mem (sub hp)).mpr ((Nat.dvd_of_mem_primeFactors hp).trans h),?_⟩
  intro inc
  have c : r.Coprime t := by
    apply Nat.coprime_of_dvd
    intro p pr pd pt
    have hp := pr.mem_primeFactors pd (ne_zero_of_dvd_ne_zero (NeZero.ne n) d)
    exact pr.not_dvd_one ((Nat.dvd_add_right pt).mp ((split_mem (sub hp)).mp (inc hp)))
  exact c.dvd_of_dvd_mul_left (d.trans k)

theorem same_answers (h : Mixed w) (d : r ∣ n) (e : s ∣ n)
    (u : ∀ i, Echo w i ↔ r ∣ i) (z : ∀ i, Echo v i ↔ s ∣ i) :
    (∀ i < n, Gate w (i+1) → (Echo w (i+1) ↔ Echo v (i+1))) ↔
      r.primeFactors = s.primeFactors := by
  have test (i : ℕ) (g : Gate w (i+1)) : (Echo w (i+1) ↔ Echo v (i+1)) ↔
      (r.primeFactors ⊆ split n i ↔ s.primeFactors ⊆ split n i) := by
    have k := (gate_iff h i).mp g
    rw [u,z,support_test d k,support_test e k]
  constructor
  · intro all
    obtain ⟨i,l,g,k⟩ := assigned h _ (Nat.primeFactors_mono d (NeZero.ne n))
    obtain ⟨j,a,b,c⟩ := assigned h _ (Nat.primeFactors_mono e (NeZero.ne n))
    have x := (test i g).mp (all i l g)
    have y := (test j b).mp (all j a b)
    rw [k] at x
    rw [c] at y
    exact Subset.antisymm (y.mpr (Subset.refl _)) (x.mp (Subset.refl _))
  intro eq i _ g
  rw [test i g,eq]

theorem decisive_iff (h : Mixed w) (d : r ∣ n) (u : ∀ i, Echo w i ↔ r ∣ i)
    (hp : p ∈ r.primeFactors) :
    (∀ i < n, Gate w (i+1) → Echo w (i+1) ∨ Second w (i+1)) ↔
      r.primeFactors = {p} := by
  have sub := Nat.primeFactors_mono d (NeZero.ne n)
  constructor
  · intro a
    obtain ⟨i,l,g,k⟩ := assigned h {p} (singleton_subset_iff.mpr (sub hp))
    have b := a i l g
    have c := (split_mem (sub hp) (t := i)).mp (by rw [k]; simp)
    have j : ¬Second w (i+1) := by
      rw [second_iff,u]
      intro z
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one
        ((Nat.dvd_add_right ((Nat.dvd_of_mem_primeFactors hp).trans z)).mp c)
    have o := (support_test d ((gate_iff h i).mp g)).mp ((u _).mp (b.resolve_right j))
    rw [k] at o
    exact Subset.antisymm o (singleton_subset_iff.mpr hp)
  intro eq i _ g
  have k := (gate_iff h i).mp g
  rw [second_iff,u,u]
  by_cases z : p ∣ i+1
  · exact .inl ((support_test d k).mpr (eq.symm ▸ singleton_subset_iff.mpr ((split_mem (sub hp)).mpr z)))
  have c : r.Coprime (i+1) := by
    apply Nat.coprime_of_dvd
    intro q pr pd
    have a := pr.mem_primeFactors pd (ne_zero_of_dvd_ne_zero (NeZero.ne n) d)
    rw [eq,mem_singleton] at a
    rwa [a]
  exact .inr (c.dvd_of_dvd_mul_right (d.trans k))

assert_kernel_only support_test
assert_kernel_only same_answers
assert_kernel_only decisive_iff
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
