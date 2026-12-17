import TetraStereo.Combinatorics.TernaryOrbit
import TetraStereo.Combinatorics.TernaryEven
import TetraStereo.Combinatorics.PairReduce

/-! # The 138-residue obstruction

Only the local ownership and coverage conditions enter this bound.
Constructing a palette from a hypothetical extremizer is a separate problem. -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B Q : Finset (Fin n)}
  {x y q z : Fin 5 → ℤ}
  {P : Finset (Space 3 5)} {r : Space 3 5}
namespace TernaryAt
variable {ticket : Fin n → Space 3 5} {read : Space 3 5 → Fin 5 → ℤ}
  (h : TernaryAt b F q P ticket read)
include h

theorem old_limit (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (large : 24 < F.card) :
    2 * (forced3 q P ∩ F.image (cloud 3 b)).card ≤ (forced3 q P).card + 22 := by
  by_contra! plenty
  obtain ⟨L,num,ls,rs,dis⟩ := twelve_pairs (V:=forced3 q P ∩ F.image (cloud 3 b)) inter_subset_left (show
    (forced3 q P).card + 23 ≤ 2 * (forced3 q P ∩ F.image (cloud 3 b)).card from by omega)
  have old (s) (hs : s ∈ forced3 q P ∩ F.image (cloud 3 b)) :
      ∃ i : ↥F, point 3 (fun l => b l i.val) = s := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_inter.mp hs).2
    exact ⟨⟨i,hi⟩,eq⟩
  choose a ha using fun j : ↥L => old _ (ls j.property)
  choose c hc using fun j : ↥L => old _ (rs (mem_image_of_mem (turn3 q) j.property))
  have ai : Function.Injective a := by
    intro i j eq
    apply Subtype.ext
    exact (ha i).symm.trans (by rw [eq]; exact ha j)
  have ac (i j) : a i ≠ c j := by
    intro eq
    apply dis _ i.property _ j.property
    exact (ha i).symm.trans (by rw [eq]; exact hc j)
  obtain ⟨k,unit,_,_⟩ := interior_project ho hu h.site
  have room : 2 * Fintype.card ↥L < Fintype.card ↥F := by
    rw [Fintype.card_coe,Fintype.card_coe,num]
    exact large
  have le := opposite_bound unit (omitCoord k q) a c ai ac (fun j l => by
    have eq := ternary_reflection h.site h.one (pair_vertex b (a j).val) (pair_vertex b (c j).val)
      (by rw [ha j,hc j])
    exact eq.2.2 (k.succAbove l)) room
  rw [Fintype.card_coe,num] at le
  omega

theorem tradeoff (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) :
    P.card ≤ max 134 (133 + (forced3 q P \ F.image (cloud 3 b)).card) := by
  by_cases small : F.card ≤ 24
  · have le := h.bound
    omega
  have a := h.old_limit ho hu (by omega)
  have c := forced3_bound q P
  have u := card_sdiff_add_card_inter (forced3 q P) (F.image (cloud 3 b))
  omega

theorem obstruction (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (few : 138 ≤ P.card → (forced3 q P \ F.image (cloud 3 b)).card ≤ 4) :
    P.card ≤ 137 := by
  have le := h.tradeoff ho hu
  by_contra! big
  specialize few big
  omega

end TernaryAt

assert_kernel_only TernaryAt.old_limit
assert_kernel_only TernaryAt.tradeoff
assert_kernel_only TernaryAt.obstruction
#print axioms Zakharov.Lattice.TernaryAt.obstruction
end Zakharov.Lattice
