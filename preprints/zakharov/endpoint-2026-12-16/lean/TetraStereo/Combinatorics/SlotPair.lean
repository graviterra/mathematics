import TetraStereo.Combinatorics.SlotSingle

/-! # A vertex on exactly two supports has at most three parity partners -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}

theorem paired_part (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (fi : F ∈ incident b i) (gi : G ∈ incident b i)
    (sub : S ⊆ (vertexColor b c).erase i)
    (test : ∀ j ∈ S, j ∈ F ∧ incident b i ∩ incident b j ⊆ {F,G}) :
    S.card ≤ 2 := by
  obtain ⟨f,if'⟩ := mem_incident.mp fi
  obtain ⟨g,ig⟩ := mem_incident.mp gi
  have le := paired_cap ho hu hn (mem_nontrivialPeaks.mp f).1 (mem_nontrivialPeaks.mp g).1
    ⟨i,if',ig⟩ (S.image (middle b i)) (by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨ne,col⟩ := mem_erase.mp (sub hj)
      exact paired_contact hu hi col ne.symm if' (test j hj).1 (test j hj).2)
  have inc : S ⊆ vertexColor b c := sub.trans (erase_subset _ _)
  rwa [card_image_of_injOn ((middle_inj hu hi).mono (show (S : Set (Fin n)) ⊆ _ from inc))] at le

theorem pair_order (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (eq : incident b i = {F,G}) (uniq : ∃! x, Site b G x) :
    (vertexColor b c).card ≤ 4 := by
  let D := (vertexColor b c).erase i
  have pos : (D.filter (· ∈ F)).card ≤ 2 := by
    apply paired_part ho hu hn hi (F:=F) (G:=G) (by simp [eq]) (by simp [eq]) (filter_subset _ _)
    exact fun j hj => ⟨(mem_filter.mp hj).2,eq ▸ inter_subset_left⟩
  have neg : (D.filter (· ∉ F)).card ≤ 1 := by
    have get (j) (hj : j ∈ D.filter (· ∉ F)) :
        j ∈ vertexColor b c ∧ Site b G (middle b i j) := by
      obtain ⟨col,off⟩ := mem_filter.mp hj
      obtain ⟨ne,hj'⟩ := mem_erase.mp col
      refine ⟨hj',private_contact hu hi hj' ne.symm ?_⟩
      intro U hU
      obtain ⟨ui,uj⟩ := mem_inter.mp hU
      rw [eq,mem_insert] at ui
      exact ui.resolve_left (by rintro rfl; exact off (mem_incident.mp uj).2)
    apply card_le_one.mpr
    intro j hj k hk
    exact middle_inj hu hi (get j hj).1 (get k hk).1 (uniq.unique (get j hj).2 (get k hk).2)
  have total := card_filter_add_card_filter_not (s:=D) (fun j => j ∈ F)
  have size : D.card = (vertexColor b c).card - 1 := card_erase_of_mem hi
  omega

theorem pair_size (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (two : degree b i = 2) : (vertexColor b c).card ≤ 4 := by
  obtain ⟨F,G,ne,eq⟩ := card_eq_two.mp two
  have split (U) (mem : U ∈ incident b i) : (∃! x, Site b U x) ∨ Doubled b U := by
    obtain ⟨h,s⟩ := mem_nontrivialPeaks.mp (mem_incident.mp mem).1
    exact single_or_double h s
  rcases split G (by simp [eq]) with hg|dg
  · exact pair_order ho hu hn hi eq hg
  rcases split F (by simp [eq]) with hf|df
  · exact pair_order ho hu hn hi (eq.trans (pair_comm _ _)) hf
  exact (ne (doubled_unique ho hu hn df dg)).elim

assert_kernel_only paired_part
assert_kernel_only pair_size
end Zakharov.Lattice
