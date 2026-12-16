import TetraStereo.Combinatorics.SlotRank

/-! # Common vertices and their rank bounds

All forms in the span of the specified supports vanish on their common
vertices. In particular, four independent forms leave at most two
common vertices and three independent forms leave at most four.
-/
namespace Zakharov.Lattice.NormalRules
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n d : ℕ} {b : Fin 5 → Row (Fin n)} {f : Finset (Fin n) → Form5}
  {S : Finset (Finset (Fin n))} {U : Finset (Fin n)}
variable (rules : NormalRules b f)
include rules

theorem cap (hu : UnitConfig (fun i j => b j i))
    (sub : ∀ i ∈ U, S ⊆ incident b i) (rk : 5 ≤ d + normalRank f S) :
    U.card ≤ Fintype.card (Tests d) + 1 := by
  have inc : normalSpan f S ≤ LinearMap.ker (flatRead (flatCloud b U)) := by
    intro g hg
    exact LinearMap.mem_ker.mpr (funext fun i =>
      rules.vanishes (normalSpan_mono f (sub i.val i.property) hg))
  have bnd := flat_cap (d:=d) (flatCloud b U)
    (unit_reindex hu (Function.Embedding.subtype (· ∈ U)))
    (rk.trans (Nat.add_le_add_left (Submodule.finrank_mono inc) _))
  rwa [Fintype.card_coe] at bnd

theorem common_cap (hu : UnitConfig (fun i j => b j i))
    (rk : 5 ≤ d + normalRank f (nontrivialPeaks b)) :
    (normalCommon b).card ≤ Fintype.card (Tests d) + 1 :=
  rules.cap hu (fun _ hi => (mem_normalCommon.mp hi).symm.subset) rk

theorem common_two (hu : UnitConfig (fun i j => b j i))
    (rk : 4 ≤ normalRank f (nontrivialPeaks b)) : (normalCommon b).card ≤ 2 := by
  refine (rules.common_cap (d:=1) hu (by omega)).trans ?_
  unfold Tests
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
  decide

theorem common_four (hu : UnitConfig (fun i j => b j i))
    (rk : 3 ≤ normalRank f (nontrivialPeaks b)) : (normalCommon b).card ≤ 4 := by
  refine (rules.common_cap (d:=2) hu (by omega)).trans ?_
  unfold Tests
  rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
  decide

assert_kernel_only cap
assert_kernel_only common_cap
assert_kernel_only common_two
assert_kernel_only common_four
#print axioms Zakharov.Lattice.NormalRules.common_two
end Zakharov.Lattice.NormalRules
