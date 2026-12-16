import TetraStereo.Combinatorics.LeapClockScore
import TetraStereo.Combinatorics.UniversalErasureEcho

/-! # Connecting the finite prime-power signal to the erased-clock model -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology Classical
noncomputable section

namespace Echo

theorem first_labels (S : Set ℕ) (L r : ℝ) :
    (∑ i ∈ (primes S).seen L, max (L / (primes S).time i - 1) 0) =
    ∑ i ∈ labels S L with i.2 = 1, hinge r i L := by
  apply Finset.sum_bij (fun i _ => (i.val,1))
  · intro i hi
    refine Finset.mem_filter.mpr ⟨(mem_labels _).mpr ⟨⟨i.property.1,i.property.2,by simp⟩,?_⟩,
      rfl⟩
    simpa [knot] using (show log i.val ≤ L from ((primes S).mem i _).mp hi)
  · exact fun _ _ _ _ e => Subtype.ext (Prod.mk.inj e).1
  · rintro ⟨p,k⟩ h
    obtain ⟨h,e⟩ := Finset.mem_filter.mp h
    change k=1 at e
    subst k
    obtain ⟨⟨hp,hp',_⟩,l⟩ := (mem_labels _).mp h
    refine ⟨⟨p,hp,hp'⟩,((primes S).mem _ _).mpr ?_,rfl⟩
    simpa [knot] using l
  intro i _
  rw [hinge_eq _ i.property.1]
  simp [primes]

theorem tail_labels (S : Set ℕ) (L r : ℝ) :
    (∑ i ∈ (primes S).seen (L/2), ∑ j ∈ Finset.range ⌊2*L⌋₊,
      r^(j+1) * max (L / (primes S).time i - (j+2:ℕ)) 0) =
    ∑ i ∈ labels S L with ¬ i.2 = 1, hinge r i L := by
  let H (w : Keys S × ℕ) := r^(w.2+1) * max (L/(primes S).time w.1 - (w.2+2:ℕ)) 0
  have eq (p : Keys S) (j : ℕ) : H (p,j) = hinge r (p.val,j+2) L := by
    rw [hinge_eq _ p.property.1]
    rfl
  rw [← Finset.sum_product _ _ H]
  apply Finset.sum_bij_ne_zero (fun w _ _ => (w.1.val,w.2+2))
  · rintro ⟨p,j⟩ _ hn
    rw [eq] at hn
    refine Finset.mem_filter.mpr ⟨(mem_labels _).mpr
      ⟨⟨p.property.1,p.property.2,Nat.succ_pos _⟩,?_⟩,by simp⟩
    by_contra! big
    apply hn
    rw [hinge,max_eq_right (sub_nonpos.mpr big.le),mul_zero]
  · rintro ⟨p,j⟩ _ _ ⟨q,k⟩ _ _ e
    have h := Prod.mk.inj e
    exact Prod.ext (Subtype.ext h.1) (Nat.add_right_cancel h.2)
  · rintro ⟨p,k⟩ h hn
    obtain ⟨h,ne⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨hp,hs,hk⟩,_⟩ := (mem_labels _).mp h
    change 0 < k at hk
    change ¬ k = 1 at ne
    obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    let i : Keys S := ⟨p,hp,hs⟩
    have good : H (i,j) ≠ 0 := by rw [eq]; exact hn
    refine ⟨(i,j),Finset.mem_product.mpr ?_,good,rfl⟩
    by_contra! bad
    apply good
    exact (primes S).tail_cutoff L r i j (or_iff_not_imp_left.mpr fun e => bad (of_not_not e))
  exact fun _ _ _ => eq _ _

theorem loss_signal (S : Set ℕ) {L : ℝ} (p : 0 < L) (r : ℝ) :
    (primes S).loss L r = L^2 / exp (L/2) * signal S r L := by
  rw [(primes S).loss_eq L r p,Clocks.tail,← mul_add,first_labels S L r,tail_labels,
    Finset.sum_filter_add_sum_filter_not,signal]

theorem signal_split (S : Set ℕ) (L r : ℝ) :
    signal univ r L = signal S r L + signal Sᶜ r L := by
  have e : (labels univ L).filter (fun i => i.1 ∈ S) = labels S L := by
    ext i
    simp only [Finset.mem_filter,mem_labels,Valid,mem_univ]
    tauto
  have f : (labels univ L).filter (fun i => i.1 ∉ S) = labels Sᶜ L := by
    ext i
    simp only [Finset.mem_filter,mem_labels,Valid,mem_univ,mem_compl_iff]
    tauto
  rw [signal,signal,signal,← e,← f,Finset.sum_filter_add_sum_filter_not]

theorem continuous_signal (S : Set ℕ) (L : ℝ) :
    Continuous (fun r => signal S r L) :=
  continuous_finset_sum _ fun _ _ =>
    ((continuous_id.pow _).div_const _).mul continuous_const

end Echo
end
assert_kernel_only Echo.first_labels
assert_kernel_only Echo.tail_labels
assert_kernel_only Echo.loss_signal
assert_kernel_only Echo.signal_split
assert_kernel_only Echo.continuous_signal
end TetraStereo.Combinatorics.Universal.Erasure
