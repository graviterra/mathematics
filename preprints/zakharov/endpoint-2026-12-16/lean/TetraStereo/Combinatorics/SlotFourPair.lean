import TetraStereo.Combinatorics.SlotPair

/-! # Distinct two-support patterns within one color of size four

If two vertices had the same pair of supports, at least one support
would have a unique private site. Every third vertex would then have
to lie on the other support, since otherwise its two distinct midpoints
would both be private on the first. This exceeds the paired cap.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G : Finset (Fin n)}
  {i j k : Fin n} {c : Fin 5 → Fin 2}

private theorem private_off (hu : UnitConfig (fun i j => b j i))
    (hi : i ∈ vertexColor b c) (hk : k ∈ vertexColor b c) (ki : k ≠ i)
    (eq : incident b i = {F,G}) (off : k ∉ F) :
    Site b G (middle b k i) := by
  apply private_contact hu hk hi ki
  intro U hU
  obtain ⟨uk,ui⟩ := mem_inter.mp hU
  rw [eq,mem_insert] at ui
  exact ui.resolve_left (by rintro rfl; exact off (mem_incident.mp uk).2)

private theorem repeated_order (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ij : i ≠ j)
    (eq : incident b i = {F,G}) (ej : incident b j = {F,G}) (uniq : ∃! x, Site b G x) :
    (vertexColor b c).card ≤ 3 := by
  have see (k : Fin n) (hk : k ∈ (vertexColor b c).erase i) : k ∈ F := by
    obtain ⟨ki,hk⟩ := mem_erase.mp hk
    by_contra off
    have kj : k ≠ j := by
      rintro rfl
      exact off (mem_incident.mp (show F ∈ incident b k by simp [ej])).2
    exact ij (middle_inj hu hk hi hj (uniq.unique (private_off hu hi hk ki eq off)
      (private_off hu hj hk kj ej off)))
  have le := paired_part ho hu hn hi (F:=F) (G:=G) (by simp [eq]) (by simp [eq])
    (Finset.Subset.refl _) (fun k hk => ⟨see k hk,eq ▸ inter_subset_left⟩)
  rw [card_erase_of_mem hi] at le
  omega

theorem four_distinct (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ij : i ≠ j)
    (four : 4 ≤ (vertexColor b c).card) (two : degree b i = 2) :
    incident b i ≠ incident b j := by
  intro e
  obtain ⟨F,G,ne,eq⟩ := card_eq_two.mp two
  have split (U) (mem : U ∈ incident b i) : (∃! x, Site b U x) ∨ Doubled b U := by
    obtain ⟨h,s⟩ := mem_nontrivialPeaks.mp (mem_incident.mp mem).1
    exact single_or_double h s
  rcases split G (by simp [eq]) with ug|dg
  · have le := repeated_order ho hu hn hi hj ij eq (e.symm.trans eq) ug
    omega
  rcases split F (by simp [eq]) with uf|df
  · have rev := eq.trans (pair_comm _ _)
    have le := repeated_order ho hu hn hi hj ij rev (e.symm.trans rev) uf
    omega
  exact ne (doubled_unique ho hu hn df dg)

theorem four_private (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ij : i ≠ j)
    (four : 4 ≤ (vertexColor b c).card) (two : degree b i = 2) (other : degree b j = 2) :
    ∃ U ∈ incident b i, Site b U (middle b i j) := by
  obtain ⟨U,hU⟩ := contact hu hi hj ij
  have lt : (incident b i ∩ incident b j).card < (incident b i).card := by
    by_contra! le
    have sub : incident b i ⊆ incident b j := by
      rw [← eq_of_subset_of_card_le inter_subset_left le]
      exact inter_subset_right
    exact four_distinct ho hu hn hi hj ij four two
      (eq_of_subset_of_card_le sub (le_of_eq (other.trans two.symm)))
  change (incident b i).card = 2 at two
  have one : (incident b i ∩ incident b j).card ≤ 1 := by omega
  refine ⟨U,(mem_inter.mp hU).1,private_contact hu hi hj ij ?_⟩
  exact fun _ hx => mem_singleton.mpr (card_le_one.mp one _ hx _ hU)

assert_kernel_only four_distinct
assert_kernel_only four_private
end Zakharov.Lattice
