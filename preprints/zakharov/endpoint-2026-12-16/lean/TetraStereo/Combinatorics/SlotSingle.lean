import TetraStereo.Combinatorics.SlotContact

/-! # Parity classes containing a vertex of degree one -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}


theorem slot_positive (hu : UnitConfig (fun i j => b j i))
    (hi : i ∈ vertexColor b c) (many : 1 < (vertexColor b c).card) :
    0 < degree b i := by
  obtain ⟨j,hj,ne⟩ := exists_mem_ne many i
  obtain ⟨F,hf⟩ := contact hu hi hj ne.symm
  exact card_pos.mpr ⟨F,(mem_inter.mp hf).1⟩

theorem single_middle (hu : UnitConfig (fun i j => b j i))
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ne : i ≠ j)
    (one : incident b i = {F}) : Site b F (middle b i j) :=
  private_contact hu hi hj ne (one ▸ inter_subset_left)

theorem single_size (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (one : degree b i = 1) :
    (vertexColor b c).card ≤ 3 := by
  obtain ⟨F,hf⟩ := card_eq_one.mp one
  let S := (vertexColor b c).erase i
  have sub : S ⊆ vertexColor b c := erase_subset _ _
  have le := private_site_cap ho hu hn (F:=F) (S.image (middle b i)) (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact single_middle hu hi (sub hj) (mem_erase.mp hj).1.symm hf)
  rw [card_image_of_injOn ((middle_inj hu hi).mono (show (S : Set (Fin n)) ⊆ _ from sub)),
    show S.card = _ from card_erase_of_mem hi] at le
  omega

theorem single_unique (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (many : 3 ≤ (vertexColor b c).card)
    (one : degree b i = 1) (two : degree b j = 1) : i = j := by
  by_contra ij
  obtain ⟨F,hf⟩ := card_eq_one.mp one
  obtain ⟨G,hg⟩ := card_eq_one.mp two
  obtain ⟨U,hu'⟩ := contact hu hi hj ij
  have eq : F = G := by
    rw [hf,hg] at hu'
    simp only [mem_inter,mem_singleton] at hu'
    exact hu'.1.symm.trans hu'.2
  subst G
  obtain ⟨k,hk,kj⟩ := exists_mem_ne (show 1 < ((vertexColor b c).erase i).card by
    rw [card_erase_of_mem hi]; omega) j
  obtain ⟨ki,hk⟩ := mem_erase.mp hk
  have xy := (middle_inj hu hi).ne hj hk kj.symm
  have xz : middle b i j ≠ middle b j k := by
    rw [middle_comm b i j]
    exact (middle_inj hu hj).ne hi hk ki.symm
  have yz : middle b i k ≠ middle b j k := by
    rw [middle_comm b i k,middle_comm b j k]
    exact (middle_inj hu hk).ne hi hj ij
  exact yz ((single_middle hu hi hj ij hf).second_unique
    (single_middle hu hi hk ki.symm hf) (single_middle hu hj hk kj.symm hg)
    ho hu hn xy.symm xz.symm)

assert_kernel_only single_size
assert_kernel_only single_unique
end Zakharov.Lattice
