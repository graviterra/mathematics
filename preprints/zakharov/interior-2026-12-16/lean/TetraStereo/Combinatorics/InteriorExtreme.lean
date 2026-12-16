import TetraStereo.Combinatorics.InteriorHull

/-! # A unit label is never a convex combination of the others

Mix the supposed combination with the label itself and restrict to
the strictly positive support. Every integral row in the rational
affine span then has integral mean, contradicting the unit test.
-/
namespace Zakharov.Interior
open Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {X : Configuration ι 4}

theorem unit_extreme (hu : UnitConfig X) : Extreme (fun i => column (X i)) := by
  intro i a nn ai eq
  have mass : ∑ j, a j = 1 := by simpa [column,sum_apply] using congrFun eq none
  have coord (l) : ∑ j, a j * (X j l : ℝ) = (X i l : ℝ) := by
    simpa [column,sum_apply] using congrFun eq (some l)
  obtain ⟨j,hj⟩ : ∃ j, 0 < a j := by
    by_contra! no
    have zero (k) := le_antisymm (no k) (nn k)
    simp [zero] at mass
  have ne : j ≠ i := by rintro rfl; exact hj.ne' ai
  let θ (k : ι) := (a k + if k = i then 1 else 0) / 2
  let S := univ.filter (fun k => 0 < θ k)
  have mem : i ∈ S := by simp [S,θ,ai]
  have mem' : j ∈ S := mem_filter.mpr ⟨mem_univ _,by simp [θ,ne,hj]⟩
  let t : ↥S := ⟨i,mem⟩
  letI : Nontrivial ↥S := ⟨⟨⟨j,mem'⟩,t,fun e => ne (congrArg Subtype.val e)⟩⟩
  let Y : Configuration ↥S 4 := fun k => X k.val
  have sub : UnitConfig Y := unit_reindex hu (Function.Embedding.subtype (· ∈ S))
  obtain ⟨_,_,M,_,hf,ht⟩ := Short.rational_test sub le_rfl
  have zero (k) (hk : k ∉ S) : θ k = 0 := by
    have nonpos := le_of_not_gt (show ¬ 0 < θ k from fun h => hk (mem_filter.mpr ⟨mem_univ _,h⟩))
    apply le_antisymm nonpos
    exact div_nonneg (add_nonneg (nn k) (by split <;> norm_num)) (by norm_num)
  have tot : ∑ k : ↥S, θ k.val = 1 := by
    refine (sum_attach S θ).trans ((sum_subset (subset_univ S) (fun k _ hk => zero k hk)).trans ?_)
    unfold θ
    rw [← sum_div,sum_add_distrib,mass]
    norm_num
  have bal (l) : ∑ k : ↥S, θ k.val * (Y k l : ℝ) = (Y t l : ℝ) := by
    let f (k) := θ k * (X k l : ℝ)
    refine (sum_attach S f).trans ((sum_subset (subset_univ S)
      (fun k _ hk => by simp [f,zero k hk])).trans ?_)
    simp only [f,θ,Y,t,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,coord,
      ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
    ring
  apply ht
  refine ⟨fun k => θ k.val,fun k => (mem_filter.mp k.property).2,tot,?_⟩
  intro r hr
  obtain ⟨c,u,he⟩ := ShortTarget.affine_span (M.map (Int.castRingHom ℚ))
    (fun k l => (Y k l : ℚ)) hf _ hr
  have real_eq (k) : (r k : ℝ) = (c : ℝ) + ∑ l, (u l : ℝ) * Y k l := by
    simpa using congrArg (fun v : ℚ => (v : ℝ)) (he k)
  refine ⟨r t,?_⟩
  simp only [real_eq,mul_add,sum_add_distrib,←sum_mul,tot,one_mul,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm (θ _),←mul_sum,bal]

assert_kernel_only unit_extreme
#print axioms Zakharov.Interior.unit_extreme
end Zakharov.Interior
