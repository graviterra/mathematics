import TetraStereo.Gaussian.ProbabilityMaskExpand
import TetraStereo.Gaussian.ProbabilityMaskPortions

/-!
# Graviterra — the vector equivalence class of a positive part

Only a bounded ratio along the given ultrafilter is needed. In particular,
all regions of positive limiting proportion are equivalent. Every region
of proportion zero acts as the zero projection.
-/

noncomputable section
namespace Graviterra.ProbabilityMask
open Set Function Hat Shear Filter MatrixSlots
open scoped Topology

variable {A B : Region} {a b : ℝ} {u : Ultrafilter ℕ}

def portionAt (u : Ultrafilter ℕ) (A : Region) (a : ℝ) : Prop :=
  Tendsto (fun n => ((A n).card : ℝ) / 2^(depth n)) (u : Filter ℕ) (𝓝 a)

theorem ratio (p : portionAt u A a) (ha : 0 < a) (B : Region) :
    ∃ k : ℕ, ∀ᶠ n in u, (B n).card ≤ (k+1)*(A n).card := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/a)
  have h : 1 < ((k:ℝ)+1)*a := ((div_lt_iff₀ ha).mp hk).trans_le
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le)
  have t := (tendsto_const_nhds (x := (k:ℝ)+1)).mul p
  refine ⟨k,?_⟩
  filter_upwards [t.eventually (Ioi_mem_nhds h)] with n hn
  change 1 < ((k:ℝ)+1)*(((A n).card : ℝ)/2^(depth n)) at hn
  rw [← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul] at hn
  have ub := Finset.card_le_univ (B n)
  rw [bits_card] at ub
  exact le_trans ub (by exact_mod_cast hn.le)

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ atTop) [Module ℚ (Space (gaussian I u hu))]

theorem increasing (p : portionAt u A a) (ha : 0 < a)
    (h : ∀ᶠ n in u, (A n).card ≤ (B n).card) : Linked I u hu A B := by
  obtain ⟨k,hk⟩ := ratio p ha B
  let C : Region := fun n =>
    if (A n).card ≤ (B n).card ∧ (B n).card ≤ (k+1)*(A n).card then B n else A n
  have e : ∀ᶠ n in u, C n = B n := (h.and hk).mono fun _ t => if_pos t
  have l (n) : (A n).card ≤ (C n).card := by
    unfold C
    split
    · rename_i l
      exact l.1
    exact le_rfl
  have r (n) : (C n).card ≤ (k+1)*(A n).card := by
    unfold C
    split
    · rename_i l
      exact l.2
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold Linked
  rw [← agree I u hu e]
  exact bounded_ratio I u hu k l r

theorem positive (p : portionAt u A a) (q : portionAt u B b) (ha : 0 < a) (hb : 0 < b) :
    Linked I u hu A B := by
  have e : (∀ᶠ n in u, (A n).card ≤ (B n).card) ∨ (∀ᶠ n in u, (B n).card ≤ (A n).card) :=
    Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_total _ _)
  rcases e with l|l
  · exact increasing I u hu p ha l
  exact (increasing I u hu q hb l).reverse

omit [Module ℚ (Space (gaussian I u hu))] in
theorem vanish (p : portionAt u A 0) : proj I u hu A = 0 := by
  apply (liftEnd_zero_iff _ _).mpr
  apply p.congr
  intro n
  exact ((repeat_size I (slotMap (available n) (MatrixSlots.select (A n)))).trans
    (project_size (available n) (A n))).symm

theorem equivalent (p : portionAt u A a) (q : portionAt u B b) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : a = 0 ↔ b = 0) : Linked I u hu A B := by
  rcases ha.eq_or_lt with l|l
  · have t := e.mp l.symm
    subst a b
    unfold Linked
    rw [vanish I u hu p,vanish I u hu q]
    exact Link.refl (Subring.zero_mem (ring I u hu)) rfl
  exact positive I u hu p q l (hb.lt_of_ne (Ne.symm (mt e.mpr l.ne')))

#print axioms ratio
#print axioms increasing
#print axioms positive
#print axioms vanish
#print axioms equivalent

end Graviterra.ProbabilityMask
end
