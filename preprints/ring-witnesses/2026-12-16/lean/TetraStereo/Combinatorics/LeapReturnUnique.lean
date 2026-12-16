import TetraStereo.Combinatorics.LeapReturnAnswers

/-! # One occurrence per question, without squarefreeness -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic
open Finset Defect
variable {n : ℕ} [NeZero n] {w : ZMod n → Bool}

private theorem unique_time {s t : ℕ} (a : n ∣ s*(s+1)) (b : n ∣ t*(t+1))
    (e : ∀ p ∈ n.primeFactors, p ∣ s+1 ↔ p ∣ t+1)
    (l : t ≤ s) (u : s < n) : s = t := by
  have c : n.Coprime (s+t+1) := by
    apply Nat.coprime_of_dvd
    intro p pr pn d
    have r := e p (Nat.mem_primeFactors.mpr ⟨pr,pn,NeZero.ne n⟩)
    rcases pr.dvd_mul.mp (pn.trans a) with k|k
    · have j := (Nat.dvd_add_right k).mp (show p ∣ s+(t+1) by rwa [← add_assoc])
      exact pr.not_dvd_one ((Nat.dvd_add_right k).mp (r.mpr j))
    have j := (Nat.dvd_add_right (r.mp k)).mp
      (show p ∣ t+1+s by rwa [add_comm (t+1),← add_assoc])
    exact pr.not_dvd_one ((Nat.dvd_add_right j).mp k)
  have z : n ∣ (s+t+1)*(s-t) := by
    have id : (s+t+1)*(s-t) = s*(s+1)-t*(t+1) := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [Nat.add_sub_cancel_left,eq_tsub_iff_add_eq_of_le (by gcongr)]
      ring
    rw [id]
    exact Nat.dvd_sub a b
  have g := c.dvd_of_dvd_mul_left z
  by_contra ne
  have := Nat.le_of_dvd (show 0 < s-t by omega) g
  omega

/-- The prime split at a gate is a complete invariant of the tick within one cycle. -/
theorem one_question_one_tick (h : Mixed w) (A : Finset ℕ) (ha : A ⊆ n.primeFactors) :
    ∃! t : ℕ, t < n ∧ Gate w (t+1) ∧
      (∀ p ∈ n.primeFactors, p ∈ A ↔ p ∣ t+1) := by
  obtain ⟨s,hs,k,l,r⟩ := all_questions A ha
  have j := k w h
  have split (p : ℕ) (hp : p ∈ n.primeFactors) : p ∈ A ↔ p ∣ s+1 := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have a := primitive_pulse pr.two_le
    refine ⟨fun hA => (echo_primitive d a _).mp (l p hA _ a), ?_⟩
    intro b
    by_contra x
    have ps := (echo_primitive d a _).mp ((second_iff _ s).mp
      (r p (mem_sdiff.mpr ⟨hp,x⟩) _ a))
    exact pr.not_dvd_one ((Nat.dvd_add_right ps).mp b)
  refine ⟨s,⟨hs,j,split⟩,?_⟩
  rintro t ⟨ht,g,u⟩
  have m := (gate_iff h s).mp j
  have v := (gate_iff h t).mp g
  rcases le_total s t with o|o
  · exact unique_time v m (fun p hp => (u p hp).symm.trans (split p hp)) o ht
  exact (unique_time m v (fun p hp => (split p hp).symm.trans (u p hp)) o hs).symm

assert_kernel_only one_question_one_tick
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
