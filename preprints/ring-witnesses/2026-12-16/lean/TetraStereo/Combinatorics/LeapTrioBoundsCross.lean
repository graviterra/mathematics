import TetraStereo.Combinatorics.LeapTrioBoundsOwn

/-!
# Upper bounds on grids different from the source period

Every residue has the same initial count r. Charge the extra sites at
their actual residues. In addition to the concentrated error estimate
we can cap the final count at the physical size of one residue class.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
open Finset

variable {p j k W : ℕ} {x : ℕ → Bool} {w : ZMod 210 → Bool}

theorem residue_cap (w : ZMod 210 → Bool) (dv : j ∣ 210) (i : Fin j) :
    counts w j i ≤ 210/j := by
  have jp : 0 < j := Nat.pos_of_dvd_of_pos dv (by decide)
  unfold counts
  rw [← card_range (210/j)]
  apply card_le_card_of_injOn (fun z : ZMod 210 => z.val / j)
  · intro z _
    refine mem_coe.mpr (mem_range.mpr ((Nat.div_lt_iff_lt_mul jp).mpr ?_))
    rw [Nat.div_mul_cancel dv]
    exact z.val_lt
  intro a ha b hb e
  have ra := (mem_filter.mp (mem_coe.mp ha)).2.2
  have rb := (mem_filter.mp (mem_coe.mp hb)).2.2
  change a.val/j = b.val/j at e
  apply ZMod.val_injective 210
  have A := Nat.div_add_mod a.val j
  rw [e,ra] at A
  have B := Nat.div_add_mod b.val j
  rw [rb] at B
  exact A.symm.trans B

theorem capped_moment (c z : Fin j → ℕ) {r t : ℕ}
    (initial : ∀ i, c i ≤ r + z i) (capacity : ∀ i, c i ≤ t) :
    (∑ i, c i ^ 2) ≤ r*(∑ i, c i) + (∑ i, z i)*t := by
  have each (i : Fin j) : c i ^ 2 ≤ r*c i + z i*t := by
    rw [pow_two]
    refine (Nat.mul_le_mul_right _ (initial i)).trans ?_
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (capacity i)) _
  have bound := sum_le_sum (s := univ) (fun i _ => each i)
  rwa [sum_add_distrib,← mul_sum,← sum_mul] at bound

theorem error_budget (src : PrimeWord 210 p x) (loss : Close x w 29)
    (wt : weight p x = k) (size : upCount w = W) (pr : j.Prime) (dv : j ∣ 210)
    (ne : j ≠ p) :
    ∃ z : Fin j → ℕ, (∑ i, z i) ≤ (W+29-k*(210/p))/2 ∧
      ∀ i, counts w j i ≤ 210/(p*j)*k + z i := by
  obtain ⟨qr,pn,hx⟩ := src
  obtain ⟨_,_,budget⟩ := constraints pn hx loss
  rw [size,wt] at budget
  refine ⟨counts (added (Defect.register 210 x) w) j,?_,?_⟩
  · rw [sum_counts _ dv]
    omega
  intro i
  have a := extra (Defect.register 210 x) w i
  rwa [counts_cross pr qr dv pn ne hx,wt,Nat.mul_comm j p] at a

theorem cross_bound (src : PrimeWord 210 p x) (loss : Close x w 29)
    (wt : weight p x = k) (size : upCount w = W) (hj : j = 5 ∨ j = 7) (ne : j ≠ p) :
    let r := 210/(p*j)*k
    let b := (W+29-k*(210/p))/2
    mom w j ≤ r*(W+b)+b^2 ∧ mom w j ≤ r*(W+b)+b*(210/j-r) := by
  have pr : j.Prime := by rcases hj with rfl|rfl <;> decide
  have dv : j ∣ 210 := by rcases hj with rfl|rfl <;> decide
  obtain ⟨z,budget,cap⟩ := error_budget src loss wt size pr dv ne
  let r := 210/(p*j)*k
  let b := (W+29-k*(210/p))/2
  have up := moment_upper (counts w j) z cap
  have lim := capped_moment (counts w j) z cap (residue_cap w dv)
  rw [sum_counts w dv,size] at up lim
  refine ⟨up.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left budget _))
    (Nat.pow_le_pow_left budget _)),lim.trans ?_⟩
  calc
    _ ≤ r*W + b*(r+(210/j-r)) := Nat.add_le_add_left
      (Nat.mul_le_mul budget (by omega : 210/j ≤ r+(210/j-r))) _
    _ = r*(W+b)+b*(210/j-r) := by ring

assert_kernel_only residue_cap
assert_kernel_only capped_moment
assert_kernel_only error_budget
assert_kernel_only cross_bound

end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
