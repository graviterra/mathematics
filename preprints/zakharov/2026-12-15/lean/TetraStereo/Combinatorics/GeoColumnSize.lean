import TetraStereo.Combinatorics.GeoColumnGap
import TetraStereo.Combinatorics.GeoColumnPlane

/-!
# A uniform bound on the number of sites

Moving 1/216 of a distribution between two labels with the same
planar coordinates keeps its barycentre fixed. The height band thus
allows at most 217 distinct integer heights in each column.
-/
namespace Zakharov.Slice
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)} {u v : ℤ}

theorem column_pair (h : HollowImage b)
    (strong : ∀ i, ∃ μ : Fin m → ℝ, Column b u v μ ∧ 1/216 ≤ μ i)
    {i j : Fin m} (hx : b 0 i = b 0 j) (hy : b 1 i = b 1 j) :
    |b 2 i - b 2 j| ≤ 216 := by
  obtain ⟨θ,pos,center⟩ := positive_column strong (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨μ,base,large⟩ := strong i
  let ν (t) := μ t - (if t = i then 1/216 else 0) + (if t = j then 1/216 else 0)
  have shift (x : Fin m → ℝ) : ∑ t, ν t * x t =
      (∑ t, μ t * x t) - (x i - x j) / 216 := by
    simp [ν,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,ite_mul]
    ring
  have other : Column b u v ν := by
    refine ⟨fun t => ?_,?_,?_,?_⟩
    · refine add_nonneg (sub_nonneg.mpr ?_) ?_
      · split
        · next eq => exact eq.symm ▸ large
        · exact base.1 t
      · split <;> norm_num
    · simpa only [mul_one,base.2.1,sub_self,zero_div,sub_zero] using shift (fun _ => 1)
    · rw [shift,hx,sub_self,zero_div,sub_zero,base.2.2.1]
    · rw [shift,hy,sub_self,zero_div,sub_zero,base.2.2.2]
  have gap := column_gap h pos center base other
  rw [shift,sub_sub_cancel,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 216),
    div_le_iff₀ (by norm_num),one_mul] at gap
  exact_mod_cast gap

theorem column_size (h : HollowImage b)
    (strong : ∀ i, ∃ μ : Fin m → ℝ, Column b u v μ ∧ 1/216 ≤ μ i)
    (plane : InPlane b) (inj : Function.Injective (fun i l => b l i)) : m ≤ 10633 := by
  let code (i : Fin m) : Fin 7 × Fin 7 × Fin 217 :=
    (⟨(b 0 i+2).toNat,by have := plane i; omega⟩,
     ⟨(b 1 i+2).toNat,by have := plane i; omega⟩,
     ⟨(b 2 i%217).toNat,by omega⟩)
  have one : Function.Injective code := by
    intro i j he
    have hi := plane i
    have hj := plane j
    have hx : b 0 i = b 0 j := by
      have e := congrArg (fun z => z.1.val) he
      dsimp only [code] at e
      omega
    have hy : b 1 i = b 1 j := by
      have e := congrArg (fun z => z.2.1.val) he
      dsimp only [code] at e
      omega
    have hz : b 2 i = b 2 j := by
      have e := congrArg (fun z => z.2.2.val) he
      dsimp only [code] at e
      have gap := abs_le.mp (column_pair h strong hx hy)
      omega
    apply inj
    funext l
    fin_cases l
    · exact hx
    · exact hy
    · exact hz
  simpa using Fintype.card_le_of_injective code one

assert_kernel_only column_pair
assert_kernel_only column_size
end Zakharov.Slice
