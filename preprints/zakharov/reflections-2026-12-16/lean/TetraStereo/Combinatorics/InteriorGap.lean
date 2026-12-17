import TetraStereo.Combinatorics.InteriorCoordinates

/-! # Two vertices per gap

Place each exterior vertex in the gap containing its ratio. If two such
vertices in one gap have the same sign, subtract a positive multiple of
one set of coordinates from the other. Every residual coefficient is
nonnegative, contradicting extremality of one of the vertices.
-/
namespace Zakharov.Interior
open Finset Submodule Module
open scoped Classical
variable {ι : Type} [Fintype ι] {X : ι → V} {q : V} {t : ι → ℝ}
  {S : Finset ι} {a : ↥S → ℝ}

variable {j k : ι} {c d : ℝ}

theorem Extreme.block (ext : Extreme X) (hj : j ∉ S) (diff : j ≠ k)
    (hc : 0 ≤ c) (ha : ∀ i, 0 ≤ a i) :
    c • X k + ∑ i : ↥S, a i • X i.val ≠ X j := by
  let w (l : ι) := if e : l ∈ S then a ⟨l,e⟩ else 0
  have hw (l : ↥S) : w l.val = a l := by simp [w,l.property]
  have nw (l) : 0 ≤ w l := by unfold w; split; exact ha _; exact le_rfl
  have sum : ∑ l, w l • X l = ∑ i, a i • X i.val := by
    rw [←sum_subset (subset_univ S) (show ∀ i ∈ univ, i ∉ S → w i • X i = 0 from
      fun i _ hi => by simp [w,hi]),←sum_attach]
    simp only [hw]
    rfl
  let f (l) := (if l = k then c else 0) + w l
  have nn (l) : 0 ≤ f l := add_nonneg (by split <;> simp [hc]) (nw _)
  intro eq
  apply ext j f nn (by simp [f,diff,w,hj])
  simpa [f,add_smul,sum_add_distrib,ite_smul,sum] using eq

noncomputable def below (S : Finset ι) (t : ι → ℝ) (j : ι) :=
  S.filter fun i => t i < t j

omit [Fintype ι] in
theorem no_eq (inj : Function.Injective t) (hj : j ∉ S) (i : ↥S) : t i.val ≠ t j :=
  inj.ne fun e => hj (e ▸ i.property)

theorem in_gap (ext : Extreme X) (hx : ∀ i, X i none = 1)
    (nn : ∀ i, 0 ≤ a i) (hj : j ∉ S)
    (rep : ∑ i, (c * a i / (t i.val - t j)) • X i.val = X j) :
    0 < (below S t j).card ∧ (below S t j).card < S.card := by
  let w (i : ↥S) := c * a i / (t i.val - t j)
  have mass : ∑ i, w i = 1 := by simpa [w,sum_apply,hx] using congrFun rep none
  obtain ⟨u,hu⟩ : ∃ u, 0 < w u := by
    by_contra! no
    have := sum_nonpos (s:=univ) (f:=w) (fun i _ => no i)
    exact (one_pos.not_ge (mass ▸ this : (1:ℝ) ≤ 0))
  obtain ⟨v,hv⟩ : ∃ v, w v < 0 := by
    by_contra! no
    have dif : j ≠ u.val := fun e => hj (e.symm ▸ u.property)
    exact ext.block hj dif (le_refl (0:ℝ)) no (by rw [zero_smul,zero_add]; exact rep)
  have sandwich : ∃ i k : ↥S, t i.val < t j ∧ t j < t k.val := by
    rcases le_total 0 c with hc|hc
    · refine ⟨v,u,?_,?_⟩
      · exact lt_of_not_ge fun h => hv.not_ge
          (div_nonneg (mul_nonneg hc (nn _)) (sub_nonneg.mpr h))
      exact lt_of_not_ge fun h => hu.not_ge
        (div_nonpos_of_nonneg_of_nonpos (mul_nonneg hc (nn _)) (sub_nonpos.mpr h))
    · refine ⟨u,v,?_,?_⟩
      · exact lt_of_not_ge fun h => hu.not_ge
          (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (nn _)) (sub_nonneg.mpr h))
      exact lt_of_not_ge fun h => hv.not_ge
        (div_nonneg_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc (nn _)) (sub_nonpos.mpr h))
  obtain ⟨i,k,lt,gt⟩ := sandwich
  refine ⟨card_pos.mpr ⟨i.val,mem_filter.mpr ⟨i.property,lt⟩⟩,
    card_lt_card ⟨filter_subset _ _,?_⟩⟩
  exact fun h => gt.asymm (mem_filter.mp (h k.property)).2

theorem collision (ext : Extreme X) (inj : Function.Injective t)
    (nn : ∀ i, 0 ≤ a i) (hj : j ∉ S) (hk : k ∉ S) (diff : j ≠ k)
    (rep : ∑ i, (c * a i / (t i.val - t j)) • X i.val = X j)
    (other : ∑ i, (d * a i / (t i.val - t k)) • X i.val = X k)
    (gap : below S t j = below S t k)
    (pos : 0 < c/d) (sign : 0 < c * (t j - t k)) : False := by
  let w (i : ↥S) := c * a i / (t i.val - t j) - (c/d) * (d * a i / (t i.val - t k))
  have dn : d ≠ 0 := fun h => pos.ne' (by rw [h,div_zero])
  have nonneg (i : ↥S) : 0 ≤ w i := by
    have ej := sub_ne_zero.mpr (no_eq inj hj i)
    have ek := sub_ne_zero.mpr (no_eq inj hk i)
    have den : 0 < (t i.val - t j) * (t i.val - t k) := by
      have eq : t i.val < t j ↔ t i.val < t k := by
        simpa [below,i.property] using (show i.val ∈ below S t j ↔ i.val ∈ below S t k by rw [gap])
      by_cases lt : t i.val < t j
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr lt) (sub_neg.mpr (eq.mp lt))
      exact mul_pos (lt_of_le_of_ne (sub_nonneg.mpr (le_of_not_gt lt)) ej.symm)
        (lt_of_le_of_ne (sub_nonneg.mpr (le_of_not_gt (mt eq.mpr lt))) ek.symm)
    have he : w i = c * (t j - t k) * a i / ((t i.val - t j) * (t i.val - t k)) := by
      unfold w
      field_simp
      ring
    rw [he]
    exact div_nonneg (mul_nonneg sign.le (nn i)) den.le
  apply ext.block hj diff pos.le nonneg
  simp only [w,sub_smul,mul_smul (c/d),sum_sub_distrib,←smul_sum,other,rep]
  exact add_sub_cancel _ _

assert_kernel_only in_gap
assert_kernel_only collision
end Zakharov.Interior
