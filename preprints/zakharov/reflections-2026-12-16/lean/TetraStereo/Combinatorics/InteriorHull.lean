import TetraStereo.Combinatorics.TwoSite

/-! # A normalized positive representation on at most five columns -/
namespace Zakharov.Interior
open Finset Family EmptySimplexPacking EmptySimplex.Contraction Module
open scoped Classical
variable {ι : Type} [Fintype ι]

abbrev V := Option (Fin 4) → ℝ

def ConvexReading (X : ι → V) (q : V) : Prop :=
  ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • X i = q

def Extreme (X : ι → V) : Prop :=
  ∀ (i : ι) (a : ι → ℝ), (∀ j, 0 ≤ a j) → a i = 0 → ∑ j, a j • X j ≠ X i

abbrev column (x : Fin 4 → ℤ) : V := fun l => (l.elim 1 x : ℤ)

theorem prune {X : ι → V} {q : V} (hx : ∀ i, X i none = 1)
    (h : ConvexReading X q) (hn : 5 ≤ Fintype.card ι) :
    ∃ S : Finset ι, S.card = 5 ∧ ∃ a : ↥S → ℝ,
      (∀ i, 0 ≤ a i) ∧ ∑ i : ↥S, a i • X i.val = q := by
  let A := univ.filter fun S : Finset ι => ∃ a : ι → ℝ,
    (∀ i, 0 ≤ a i) ∧ (∀ i, i ∈ S ↔ 0 < a i) ∧ ∑ i, a i • X i = q
  obtain ⟨w,nw,hw⟩ := h
  obtain ⟨S,mem,least⟩ := A.exists_min_image card
    ⟨univ.filter (fun i => 0 < w i), mem_filter.mpr
      ⟨mem_univ _,w,nw,fun _ => by simp,hw⟩⟩
  obtain ⟨a,na,ma,eq⟩ := (mem_filter.mp mem).2
  have small : S.card ≤ 5 := by
    by_contra! big
    let Y (i : ↥S) := X i.val
    have dep : ¬LinearIndependent ℝ Y := by
      intro li
      have le := li.fintype_card_le_finrank
      rw [Fintype.card_coe,finrank_fintype_fun_eq_card,Fintype.card_option,Fintype.card_fin] at le
      omega
    obtain ⟨z,hz,k,hk⟩ := Fintype.not_linearIndependent_iff.mp dep
    have mass : ∑ i, z i = 0 := by
      simpa [sum_apply,Y,hx] using congrFun hz none
    obtain ⟨i,hi⟩ : ∃ i, 0 < z i := by
      by_contra! no
      have hneg := sum_neg' (s:=univ) (f:=z) (fun j _ => no j)
        ⟨k,mem_univ _,lt_of_le_of_ne (no k) hk⟩
      exact hneg.ne mass
    let d (j : ι) := if e : j ∈ S then z ⟨j,e⟩ else 0
    have de (j : ↥S) : d j.val = z j := by simp [d,j.property]
    have dz (j) (hj : j ∉ S) : d j = 0 := by simp [d,hj]
    have ds : ∑ j, d j • X j = 0 := by
      rw [←sum_subset (subset_univ S) (show ∀ j ∈ univ, j ∉ S → d j • X j = 0 from
        fun j _ hj => by simp [dz j hj]),←sum_attach]
      simp only [de]
      exact hz
    obtain ⟨m,hm,hmax⟩ := S.exists_max_image (fun j => d j / a j) ⟨i.val,i.property⟩
    let c := d m / a m
    have hc : 0 < c := lt_of_lt_of_le (div_pos (de i ▸ hi) ((ma _).mp i.property))
      (hmax _ i.property)
    let f (j) := a j - d j / c
    have fn (j) : 0 ≤ f j := by
      apply sub_nonneg.mpr
      by_cases h : j ∈ S
      · rw [div_le_iff₀ hc,mul_comm]
        exact (div_le_iff₀ ((ma j).mp h)).mp (hmax j h)
      simpa [dz j h] using na j
    have fm : f m = 0 := by
      apply sub_eq_zero.mpr
      rw [eq_div_iff hc.ne',mul_comm]
      exact div_mul_cancel₀ _ ((ma m).mp hm).ne'
    let R := univ.filter fun j => 0 < f j
    have sub : R ⊂ S := by
      refine ⟨fun j hj => ?_,fun le => ((mem_filter.mp (le hm)).2.ne' fm)⟩
      by_contra nh
      exact nh ((ma j).mpr (by simpa [f,dz j nh] using (mem_filter.mp hj).2))
    apply (card_lt_card sub).not_ge
    apply least
    refine mem_filter.mpr ⟨mem_univ _,f,fn,fun _ => by simp [R],?_⟩
    simp only [f,div_eq_inv_mul,sub_smul,mul_smul,sum_sub_distrib,←smul_sum,ds,smul_zero,
      sub_zero,eq]
  obtain ⟨R,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ S) small (by simpa)
  refine ⟨R,size,fun i => a i.val,fun i => na _,(sum_attach R (fun j => a j • X j)).trans ?_⟩
  refine (sum_subset (subset_univ R) ?_).trans eq
  intro j _ hj
  have az := le_antisymm (le_of_not_gt (mt (ma j).mpr (mt (show j ∈ S → j ∈ R from fun hr => sub hr) hj))) (na j)
  rw [az,zero_smul]

assert_kernel_only prune
end Zakharov.Interior
