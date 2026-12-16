import TetraStereo.Combinatorics.ShortExactCapsModelsPair
import TetraStereo.Combinatorics.ShortExactCapsModelsPyramid

/-!
# Supports with a unique containing facet share its centre of mass

Integral averages force all three remaining coordinates to average
one. Mixing two such positive measures therefore preserves the
integral mean of every affine integer row on the union.
-/
namespace Zakharov.Transport.Plane
open Short Last Finset Face Small Ten
open scoped Classical

variable {m : ℕ} {P : Configuration (Fin m) 3} {S T : Finset (Fin m)} {d : I}

def wall (P : Configuration (Fin m) 3) (d : I) :=
  univ.filter fun i => bary (P i) d = 0

private theorem sum_mean (w : S → ℝ) (one : ∑ i, w i = 1) (P : Configuration (Fin m) 3) :
    ∑ j, ∑ i : S, w i * (bary (P i.val) j : ℝ) = 3 := by
  rw [sum_comm]
  simp only [← mul_sum,← Int.cast_sum,bary_total,← sum_mul,one,one_mul,Int.cast_ofNat]

private theorem bound_mean {w : S → ℝ} (pos : ∀ i, 0 < w i)
    (avg : ∀ r : S → ℤ, affine (fun i j => (P i.val j : ℚ)) r →
      ∃ k : ℤ, ∑ i, w i * (r i : ℝ) = (k : ℝ))
    (mem : ∀ i, P i ∈ model7) (j : I) (no : ¬ S ⊆ wall P j) :
    1 ≤ ∑ i : S, w i * (bary (P i.val) j : ℝ) := by
  refine mean_min pos avg _ ?_ (fun i => (bary_bounds mem i.val j).1)
    (fun e => no (fun i h => mem_filter.mpr ⟨mem_univ _,e ⟨i,h⟩⟩))
  cases j using Fin.cases with
  | zero => exact ⟨3,fun _ => -1,by simp [bary,sub_eq_add_neg]⟩
  | succ j => exact ⟨0,fun k => if k = j then 1 else 0,by simp [bary]⟩

theorem Intrinsic.wall (hs : Intrinsic P S) (mem : ∀ i, P i ∈ model7) :
    ∃ j, S ⊆ Plane.wall P j := by
  obtain ⟨w,pos,one,avg⟩ := hs
  by_contra! none
  have le := sum_le_sum (s:=univ) fun j _ => bound_mean pos avg mem j (none j)
  rw [sum_mean w one P] at le
  norm_num [I] at le

private def AtCentre (P : Configuration (Fin m) 3) (S : Finset (Fin m)) (d : I) : Prop :=
  ∃ w : S → ℝ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
    ∀ (r : S → ℤ) (a : ℚ) (v : Fin 3 → ℚ),
      (∀ i, (r i : ℚ) = a + ∑ j, v j * (P i.val j : ℚ)) →
      ∃ k : ℤ, ∑ i, w i * (r i : ℝ) = (k : ℝ) ∧
        (k : ℝ) = a + ∑ j, (v j : ℝ) * (if j.succ = d then 0 else 1)

private theorem centre (hs : Intrinsic P S) (mem : ∀ i, P i ∈ model7)
    (sub : S ⊆ wall P d) (only : ∀ j, S ⊆ wall P j → j = d) : AtCentre P S d := by
  obtain ⟨w,pos,one,avg⟩ := hs
  let val (j : I) := ∑ i : S, w i * (bary (P i.val) j : ℝ)
  let target (j : I) := if j = d then (0:ℝ) else 1
  have le (j : I) : target j ≤ val j := by
    by_cases e : j = d
    · subst j
      have zero (i : S) : bary (P i.val) d = 0 := (mem_filter.mp (sub i.property)).2
      simp [target,val,zero]
    · rw [show target j = 1 from if_neg e]
      exact bound_mean pos avg mem j (fun h => e (only j h))
  have sum : ∑ j, target j = ∑ j, val j := by
    rw [sum_mean w one P]
    have ht (j) : target j = 1 - (if j = d then 1 else 0) := by unfold target; split <;> simp
    norm_num [ht,sum_sub_distrib,I]
  have eq (j : I) : val j = target j := by
    apply le_antisymm _ (le j)
    by_contra! bad
    exact sum.not_lt (sum_lt_sum (fun l _ => le l) ⟨j,mem_univ _,bad⟩)
  refine ⟨w,pos,one,fun r a v h => ?_⟩
  obtain ⟨k,hk⟩ := avg r ⟨a,v,h⟩
  refine ⟨k,hk,?_⟩
  have e (i) : (r i : ℝ) = (a : ℝ) + ∑ j, (v j : ℝ) * (P i.val j : ℝ) := by
    exact_mod_cast h i
  rw [← hk]
  simp only [e,mul_add,sum_add_distrib,← sum_mul,one,one_mul,mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  change _ = _ * target j.succ
  rw [← eq]
  change _ = (v j : ℝ) * (∑ i : S, w i * (P i.val j : ℝ))
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem AtCentre.join (hS : AtCentre P S d) (hT : AtCentre P T d) :
    Intrinsic P (S ∪ T) := by
  obtain ⟨w,pw,one,avg⟩ := hS
  obtain ⟨v,pv,two,av⟩ := hT
  let U := S ∪ T
  let f : S → U := fun i => ⟨i.val,mem_union_left _ i.property⟩
  let g : T → U := fun i => ⟨i.val,mem_union_right _ i.property⟩
  let L (i : U) := ∑ j, if f j = i then w j else 0
  let R (i : U) := ∑ j, if g j = i then v j else 0
  let W (i : U) := (L i + R i) / 2
  have eval (r : U → ℝ) : ∑ i, W i * r i =
      ((∑ j, w j * r (f j)) + (∑ j, v j * r (g j))) / 2 := by
    simp only [W,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,L,R,sum_mul,ite_mul,zero_mul]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => if f j = i then w j * r i else 0),
      sum_comm (s:=univ) (t:=univ) (f:=fun i j => if g j = i then v j * r i else 0)]
    simp
  refine ⟨W,fun i => ?_,?_,?_⟩
  · have nl (j) (_ : j ∈ univ) : 0 ≤ if f j = i then w j else 0 := by
      split <;> first | exact (pw j).le | exact le_rfl
    have nr (j) (_ : j ∈ univ) : 0 ≤ if g j = i then v j else 0 := by
      split <;> first | exact (pv j).le | exact le_rfl
    apply half_pos
    rcases mem_union.mp i.property with h|h
    · exact add_pos_of_pos_of_nonneg (sum_pos' nl ⟨⟨i.val,h⟩,mem_univ _,by
        rw [if_pos (Subtype.ext rfl : f ⟨i.val,h⟩ = i)]; exact pw _⟩) (sum_nonneg nr)
    · exact add_pos_of_nonneg_of_pos (sum_nonneg nl) (sum_pos' nr ⟨⟨i.val,h⟩,mem_univ _,by
        rw [if_pos (Subtype.ext rfl : g ⟨i.val,h⟩ = i)]; exact pv _⟩)
  · have e := eval (fun _ => 1)
    simp only [mul_one,one,two] at e
    norm_num at e
    exact e
  · rintro r ⟨a,b,h⟩
    obtain ⟨k,hk,ke⟩ := avg (r ∘ f) a b (fun i => h (f i))
    obtain ⟨l,hl,le⟩ := av (r ∘ g) a b (fun i => h (g i))
    refine ⟨k,?_⟩
    rw [eval]
    simp only [Function.comp_apply] at hk hl
    rw [hk,hl,ke,le]
    ring

theorem MaxGroup.common_wall (hS : MaxGroup P S) (hT : MaxGroup P T)
    (mem : ∀ i, P i ∈ model7)
    (subS : S ⊆ wall P d) (subT : T ⊆ wall P d)
    (onlyS : ∀ j, S ⊆ wall P j → j = d) (onlyT : ∀ j, T ⊆ wall P j → j = d) :
    S = T := by
  have union := (centre hS.2.1 mem subS onlyS).join (centre hT.2.1 mem subT onlyT)
  exact (hS.2.2 _ union subset_union_left).symm.trans (hT.2.2 _ union subset_union_right)

assert_kernel_only Intrinsic.wall
assert_kernel_only MaxGroup.common_wall
end Zakharov.Transport.Plane
