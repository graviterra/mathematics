import TetraStereo.Combinatorics.InteriorGap

/-! # A five-vertex base leaves room for only eight exterior labels -/
namespace Zakharov.Interior
open Finset Submodule Module
open scoped Classical
variable {ι : Type} [Fintype ι] {X : ι → V} {q : V} {t : ι → ℝ}
  {S : Finset ι} {a : ↥S → ℝ}

theorem Action.thirteen (act : Action X q t) (hx : ∀ i, X i none = 1)
    (inj : Function.Injective t) (ext : Extreme X)
    (frames : ∀ B : Finset ι, B.card = 5 → Frame X B)
    (inside : ConvexReading X q) : Fintype.card ι ≤ 13 := by
  by_cases small : Fintype.card ι < 5
  · omega
  obtain ⟨B,size,w,nw,eq⟩ := prune hx inside (by omega)
  let O := Bᶜ
  have out (j : ↥O) : j.val ∉ B := mem_compl.mp j.property
  choose c non rep using fun j : ↥O =>
    act.ratio hx inj (frames B size) size eq j.val (out j)
  have bound (j : ↥O) := in_gap ext hx nw (out j) (rep j)
  let g (j : ↥O) := below B t j.val
  let key (j : ↥O) : Fin 4 × Bool := (⟨(g j).card-1, by
    have lt : (g j).card < B.card := (bound j).2
    omega⟩,decide (0 < c j))
  have uniq : Function.Injective key := by
    intro j k e
    have eqc : (g j).card = (g k).card := by
      have hd : (g j).card-1 = (g k).card-1 := congrArg (fun a => a.1.val) e
      have hj : 0 < (g j).card := (bound j).1
      have hk : 0 < (g k).card := (bound k).1
      omega
    have iff : 0 < c j ↔ 0 < c k := by simpa [key] using congrArg Prod.snd e
    have same : g j = g k := by
      rcases le_total (t j.val) (t k.val) with le|le
      · exact eq_of_subset_of_card_le (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,lt_of_lt_of_le (mem_filter.mp h).2 le⟩)
          eqc.ge
      · exact (eq_of_subset_of_card_le (fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,lt_of_lt_of_le (mem_filter.mp h).2 le⟩)
          eqc.le).symm
    by_contra ne
    have diff : j.val ≠ k.val := fun h => ne (Subtype.ext h)
    rcases lt_or_gt_of_ne (inj.ne diff) with lt|lt
    · by_cases pos : 0 < c j
      · exact collision ext inj nw (out k) (out j) diff.symm (rep k) (rep j) same.symm
          (div_pos (iff.mp pos) pos) (mul_pos (iff.mp pos) (sub_pos.mpr lt))
      have a := lt_of_le_of_ne (le_of_not_gt pos) (non j)
      have b := lt_of_le_of_ne (le_of_not_gt (mt iff.mpr pos)) (non k)
      exact collision ext inj nw (out j) (out k) diff (rep j) (rep k) same
        (div_pos_of_neg_of_neg a b) (mul_pos_of_neg_of_neg a (sub_neg.mpr lt))
    · by_cases pos : 0 < c j
      · exact collision ext inj nw (out j) (out k) diff (rep j) (rep k) same
          (div_pos pos (iff.mp pos)) (mul_pos pos (sub_pos.mpr lt))
      have a := lt_of_le_of_ne (le_of_not_gt pos) (non j)
      have b := lt_of_le_of_ne (le_of_not_gt (mt iff.mpr pos)) (non k)
      exact collision ext inj nw (out k) (out j) diff.symm (rep k) (rep j) same.symm
        (div_pos_of_neg_of_neg b a) (mul_pos_of_neg_of_neg b (sub_neg.mpr lt))
  have le := Fintype.card_le_of_injective key uniq
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_coe,O,card_compl] at le
  omega

assert_kernel_only Action.thirteen
#print axioms Zakharov.Interior.Action.thirteen
end Zakharov.Interior
