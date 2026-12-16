import TetraStereo.Combinatorics.LowBlock
import TetraStereo.Combinatorics.LowTriple
import TetraStereo.Combinatorics.LowSeven
import TetraStereo.Combinatorics.LowEnd

/-! # The noncommon labels leave too little space in rank at most four -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}
variable {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}
open Module


theorem low_excluded (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (rules : NormalRules b f)
    (pos : ∀ F ∈ nontrivialPeaks b, ∀ i, 0 ≤ valueAt (fun l => b l i) (f F))
    (low : normalRank f (nontrivialPeaks b) ≤ 4) : False := by
  apply low_end ho hu hn rules pos low
  intro c
  let S := vertexColor b c ∩ (normalCommon b)ᶜ
  change S.card ≤ 6
  by_cases big : 5 ≤ S.card
  · have sub : S ⊆ vertexColor b c := inter_subset_left
    have off (i) (hi : i ∈ S) : incident b i ≠ nontrivialPeaks b :=
      fun eq => mem_compl.mp (mem_inter.mp hi).2 (mem_normalCommon.mpr eq)
    have small (i) (hi : i ∈ S) := rules.noncommon low (off i hi)
    have few := low_few ho hu hn rules low sub big off
    have uniq := LowSeven.triple_cap ho hu hn sub few
    refine low_seven ?_ (fun F hf => low_block ho hu hn rules pos small uniq sub few hf) uniq ?_
    · intro R sr five
      exact rules.low_five pos low ho hu hn (sr.trans sub) five (fun i hi => off i (sr hi))
    · intro F hf four i hi
      obtain ⟨j,hj,priv⟩ := low_partner rules pos (small i (mem_inter.mp hi).2) uniq hf hi
        (Finset.Subset.refl _) (by rw [card_erase_of_mem hi,four])
      exact ⟨j,mem_of_mem_erase hj,(mem_erase.mp hj).1,priv⟩
  · omega

assert_kernel_only low_excluded
#print axioms Zakharov.Lattice.low_excluded
end Zakharov.Lattice
