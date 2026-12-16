import TetraStereo.Combinatorics.SlotPair

/-! # Three cyclic groups for the partners outside a triple intersection -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}

theorem cycle_edge (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (eq : incident b i = {F,G,H}) :
    ((vertexColor b c).filter (fun j => j ∈ F ∧ j ∉ H)).card ≤ 2 := by
  have fi : F ∈ incident b i := by simp [eq]
  have gi : G ∈ incident b i := by simp [eq]
  have ih := (mem_incident.mp (show H ∈ incident b i by simp [eq])).2
  apply paired_part ho hu hn hi fi gi
  · intro j hj
    obtain ⟨co,_,nh⟩ := mem_filter.mp hj
    exact mem_erase.mpr ⟨by rintro rfl; exact nh ih,co⟩
  intro j hj
  obtain ⟨_,fj,nh⟩ := mem_filter.mp hj
  refine ⟨fj,?_⟩
  intro U hU
  obtain ⟨ui,uj⟩ := mem_inter.mp hU
  simp only [eq,mem_insert,mem_singleton] at ui ⊢
  rcases ui with e|e|e
  · exact .inl e
  · exact .inr e
  subst U
  exact (nh (mem_incident.mp uj).2).elim

theorem cycle_outside (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (eq : incident b i = {F,G,H}) :
    (vertexColor b c \ (F ∩ G ∩ H)).card ≤ 6 := by
  let E (U V : Finset (Fin n)) := (vertexColor b c).filter (fun j => j ∈ U ∧ j ∉ V)
  have e₁ : (E F H).card ≤ 2 := cycle_edge ho hu hn hi eq
  have e₂ : (E G F).card ≤ 2 := cycle_edge ho hu hn hi (G:=H) (by
    rw [eq]; ext; simp only [mem_insert,mem_singleton]; tauto)
  have e₃ : (E H G).card ≤ 2 := cycle_edge ho hu hn hi (G:=F) (by
    rw [eq]; ext; simp only [mem_insert,mem_singleton]; tauto)
  have sub : vertexColor b c \ (F ∩ G ∩ H) ⊆ (E F H ∪ E G F) ∪ E H G := by
    intro j hj
    obtain ⟨col,out⟩ := mem_sdiff.mp hj
    have ne : i ≠ j := by
      rintro rfl
      exact out (mem_inter.mpr ⟨mem_inter.mpr
        ⟨(mem_incident.mp (show F ∈ incident b i by simp [eq])).2,
         (mem_incident.mp (show G ∈ incident b i by simp [eq])).2⟩,
         (mem_incident.mp (show H ∈ incident b i by simp [eq])).2⟩)
    obtain ⟨U,hU⟩ := contact hu hi col ne
    obtain ⟨ui,uj⟩ := mem_inter.mp hU
    have mem := (mem_incident.mp uj).2
    simp only [eq,mem_insert,mem_singleton] at ui
    simp only [E,mem_inter,mem_union,mem_filter,col,true_and] at out ⊢
    rcases ui with rfl|rfl|rfl <;> tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add e₁ e₂)) e₃)))

assert_kernel_only cycle_outside
#print axioms Zakharov.Lattice.cycle_outside
end Zakharov.Lattice
