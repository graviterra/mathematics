import TetraStereo.Combinatorics.LeapTrioThreeCounts

/-! # A forced cross-moment of a damaged period-three pulse

Forty-one surviving up sites exhaust the error budget. Four complete
residue classes modulo seven contribute eight sites to every class modulo
five. The last site increases one of these five counts to nine.
-/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio

open Finset

variable {x : ℕ → Bool} {w : ZMod 210 → Bool}

/-- There are exactly twenty-nine changes and no new up sites. -/
theorem three_deleted (src : PrimeWord 210 3 x) (wt : weight 3 x = 1)
    (loss : Close x w 29) (size : upCount w = 41) :
    (univ.filter fun a => Defect.register 210 x a ≠ w a).card = 29 ∧
    ∀ a, w a = true → Defect.register 210 x a = true := by
  have start : upCount (Defect.register 210 x) = 70 := by
    rw [upCount_register,show 210 = 70*3 by decide,weight_repeat src.2.2,wt]
  have balance := (account (Defect.register 210 x) w).2
  rw [start,size] at balance
  unfold Close at loss
  have empty : upCount (added (Defect.register 210 x) w) = 0 := by omega
  refine ⟨by omega,fun a ha => ?_⟩
  by_contra no
  have pos : 0 < upCount (added (Defect.register 210 x) w) :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,by simp [added,ha,no]⟩⟩
  omega

private def sites (u : ZMod 210 → Bool) (j : Fin 7) :=
  univ.filter fun a => u a = true ∧ a.val % 7 = j.val

private def cell (u : ZMod 210 → Bool) (i : Fin 5) (j : Fin 7) :=
  ((sites u j).filter fun a => a.val % 5 = i.val).card

private theorem cells_sum (u : ZMod 210 → Bool) (i : Fin 5) :
    ∑ j, cell u i j = counts u 5 i := by
  let s := univ.filter fun a => u a = true ∧ a.val % 5 = i.val
  let label (a : ZMod 210) : Fin 7 := ⟨a.val % 7,Nat.mod_lt _ (by decide)⟩
  have c (j : Fin 7) : cell u i j = (s.filter fun a => label a = j).card := by
    unfold cell
    congr 1
    ext a
    simp [s,sites,label,Fin.ext_iff,and_right_comm]
  simp_rw [c]
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ _ => mem_univ _)]
  rfl

private theorem cell_source (src : PrimeWord 210 3 x) (wt : weight 3 x = 1)
    (i : Fin 5) (j : Fin 7) : cell (Defect.register 210 x) i j = 2 := by
  have cop : Nat.Coprime 5 7 := by decide
  let a := Nat.chineseRemainder cop i.val j.val
  let k : Fin (5*7) :=
    ⟨a.val,Nat.chineseRemainder_lt_mul cop _ _ (by decide) (by decide)⟩
  have left : k.val % 5 = i.val := Eq.trans a.property.1 (Nat.mod_eq_of_lt i.isLt)
  have right : k.val % 7 = j.val := Eq.trans a.property.2 (Nat.mod_eq_of_lt j.isLt)
  have crt (t : ℕ) : t % (5*7) = k.val ↔ t % 5 = i.val ∧ t % 7 = j.val := by
    have a := Nat.modEq_and_modEq_iff_modEq_mul (a := t) (b := k.val) cop
    unfold Nat.ModEq at a
    rw [left,right,Nat.mod_eq_of_lt k.isLt] at a
    exact a.symm
  have eq : cell (Defect.register 210 x) i j =
      counts (Defect.register 210 x) (5*7) k := by
    unfold cell counts
    congr 1
    ext z
    simp [sites,crt,and_assoc,and_comm]
  rw [eq,counts_coprime (by decide : Nat.Coprime (5*7) 3) (by decide) src.2.1 src.2.2,wt]

theorem three_full (src : PrimeWord 210 3 x) (wt : weight 3 x = 1)
    (loss : Close x w 29) (size : upCount w = 41) (high : 386 ≤ mom w 7) :
    (univ.filter fun j => counts w 7 j = 10).card = 4 ∧ ∀ i, 8 ≤ counts w 5 i := by
  have sub (j : Fin 7) : sites w j ⊆ sites (Defect.register 210 x) j := by
    intro a ha
    obtain ⟨s,h,e⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨s,(three_deleted src wt loss size).2 a h,e⟩
  have ten (j : Fin 7) : (sites (Defect.register 210 x) j).card = 10 := by
    change counts (Defect.register 210 x) 7 j = 10
    rw [counts_coprime (by decide : Nat.Coprime 7 3) (by decide) src.2.1 src.2.2,wt]
  have whole := full_classes (counts w 7) (fun j => (card_le_card (sub j)).trans (ten j).le)
    ((sum_counts w (by decide : 7 ∣ 210)).trans size) high
  refine ⟨whole,fun i => ?_⟩
  let F := univ.filter fun j => counts w 7 j = 10
  have c (j) (hj : j ∈ F) : cell w i j = 2 := by
    have a : (sites w j).card = 10 := (mem_filter.mp hj).2
    have eq := eq_of_subset_of_card_le (sub j) ((ten j).trans a.symm).le
    rw [cell,eq]
    exact cell_source src wt i j
  have z : (∑ j ∈ F, cell w i j) = 8 := by
    rw [sum_congr rfl c,sum_const,smul_eq_mul,show F.card = 4 from whole]
  rw [← cells_sum,← z]
  exact sum_le_sum_of_subset (subset_univ _)

theorem three_forced (src : PrimeWord 210 3 x) (wt : weight 3 x = 1)
    (loss : Close x w 29) (size : upCount w = 41) (high : 388 ≤ mom w 7) :
    mom w 5 = 337 := by
  have a := three_full src wt loss size (by omega)
  exact fifth_moment (counts w 5) a.2 ((sum_counts w (by decide : 5 ∣ 210)).trans size)

assert_kernel_only three_deleted
assert_kernel_only three_full
assert_kernel_only three_forced

end TetraStereo.Combinatorics.Universal.Recover.Intrinsic.Trio
