import TetraStereo.Combinatorics.LowBudget
import TetraStereo.Combinatorics.LowFive
import TetraStereo.Combinatorics.LowPairSupply
import TetraStereo.Combinatorics.SlotRankCap

/-! # Excluding rank at most four given the six-label color bound

Three independent normals leave at most four vertices common to all
nontrivial supports. The remaining vertices force a parity class of
size at least five. Its incident rank forces a fourth independent
normal, leaving at most two common vertices. Four of the five lie on
one support, whose shared points consume the last available colors.
-/

namespace Zakharov.Lattice
open Finset Family
open scoped Classical

variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {f : Finset (Fin n) → Form5}
  {S : Finset (Fin n)} {c : Fin 5 → Fin 2}

theorem low_few (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (rules : NormalRules b f) (low : normalRank f (nontrivialPeaks b) ≤ 4)
    (sub : S ⊆ vertexColor b c) (big : 5 ≤ S.card)
    (off : ∀ i ∈ S, incident b i ≠ nontrivialPeaks b) :
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (incident b i ∩ incident b j).card ≤ 2 := by
  have deg (i) (hi : i ∈ S) : 3 ≤ degree b i :=
    degree_three ho hu hn (sub hi) (big.trans (card_le_card sub))
  have meet (i) (hi : i ∈ S) (j) (hj : j ∈ S) :=
    rules.overlap low (off i hi) (off j hj)
  have inj := pattern_inj ho hu hn sub big deg meet
  exact fun i hi j hj ne => meet i hi j hj fun eq => ne (inj hi hj eq)

theorem low_end (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (rules : NormalRules b f)
    (pos : ∀ F ∈ nontrivialPeaks b, ∀ i, 0 ≤ valueAt (fun l => b l i) (f F))
    (low : normalRank f (nontrivialPeaks b) ≤ 4)
    (cap : ∀ c, (vertexColor b c ∩ (normalCommon b)ᶜ).card ≤ 6) : False := by
  have many := support_floor ho hu hn
  have r3 := rules.large (by omega)
  have start : 120 ≤ (normalCommon b)ᶜ.card := by
    have := rules.common_four hu r3
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨c,big⟩ := low_big ho hu hn start
  obtain ⟨R,sub,five⟩ := exists_subset_card_eq big
  have col : R ⊆ vertexColor b c := sub.trans inter_subset_left
  have off (i) (hi : i ∈ R) : incident b i ≠ nontrivialPeaks b :=
    fun e => mem_compl.mp (mem_inter.mp (sub hi)).2 (mem_normalCommon.mpr e)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < R.card by omega)
  have deg := degree_three ho hu hn (col hi) (five.ge.trans (card_le_card col))
  have r4 : 4 ≤ normalRank f (nontrivialPeaks b) := by
    have := rules.rank_three (incident_sub b i) deg
    have := rules.rank_lt (off i hi)
    omega
  have left : 122 ≤ (normalCommon b)ᶜ.card := by
    have := rules.common_two hu r4
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨F,hf,four⟩ := rules.low_five pos low ho hu hn col five off
  have few := low_few ho hu hn rules low col five.ge off
  apply low_budget ho hu hn left cap
  exact shared_supply ho hu hn (mem_nontrivialPeaks.mp hf).1
    (inter_subset_right.trans col) inter_subset_left four
    (fun i h j k => few i (mem_inter.mp h).2 j (mem_inter.mp k).2)

assert_kernel_only low_few
assert_kernel_only low_end
#print axioms Zakharov.Lattice.low_few
#print axioms Zakharov.Lattice.low_end
end Zakharov.Lattice
