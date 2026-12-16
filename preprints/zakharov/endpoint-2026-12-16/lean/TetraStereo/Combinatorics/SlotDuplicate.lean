import TetraStereo.Combinatorics.SlotMass

/-! # Repetition forces a doubled support at every proper small contact -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}


theorem exact_contact (hu : UnitConfig (fun i j => b j i))
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ij : i ≠ j)
    (eq : incident b i ∩ incident b j = {F,G}) :
    Shared b F G (middle b i j) := by
  obtain ⟨rep,big⟩ := contact_rep hu hi hj ij
  have pins (U) (h : U ∈ incident b i ∩ incident b j) : ({i} ∪ {j}) ⊆ U := by
    obtain ⟨a,d⟩ := mem_inter.mp h
    exact union_subset (singleton_subset_iff.mpr (mem_incident.mp a).2)
      (singleton_subset_iff.mpr (mem_incident.mp d).2)
  refine ⟨_,rep,big,pins F (by simp [eq]),pins G (by simp [eq]),?_⟩
  intro T ht inc
  simpa [eq] using incident_both ht ij inc

theorem duplicate_contact (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (hk : k ∈ vertexColor b c)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j)
    (eq : incident b i = incident b j)
    (few : (incident b k ∩ incident b i).card ≤ 2) :
    ∃ F, Doubled b F ∧ Site b F (middle b i k) := by
  have ne := (middle_inj hu hk).ne hi hj ij
  have nz := card_pos.mpr (contact hu hk hi ki)
  by_cases two : (incident b k ∩ incident b i).card = 2
  · obtain ⟨A,B,ab,h⟩ := card_eq_two.mp two
    have peak (U) (mem : U ∈ incident b k ∩ incident b i) : Peak b U :=
      (mem_nontrivialPeaks.mp (mem_incident.mp (mem_inter.mp mem).1).1).1
    have e := shared_unique ho hu hn (peak A (by simp [h])) (peak B (by simp [h]))
      ab (exact_contact hu hk hi ki h) (exact_contact hu hk hj kj (by rwa [←eq]))
    exact (ne e.symm).elim
  obtain ⟨A,h⟩ := card_eq_one.mp (show (incident b k ∩ incident b i).card = 1 by omega)
  have a := private_contact hu hk hi ki h.subset
  have d := private_contact hu hk hj kj (by rw [←eq,h])
  exact ⟨A,⟨_,_,a,d,ne⟩,middle_comm b k i ▸ a⟩

theorem duplicate_outside (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ij : i ≠ j)
    (eq : incident b i = incident b j)
    (sub : S ⊆ vertexColor b c)
    (few : ∀ k ∈ S, k ≠ i ∧ k ≠ j ∧ (incident b k ∩ incident b i).card ≤ 2) :
    S.card ≤ 2 := by
  have all (k) (hk : k ∈ S) := duplicate_contact ho hu hn hi hj (sub hk)
    ij (few k hk).1 (few k hk).2.1 eq (few k hk).2.2
  by_cases h : S.Nonempty
  · obtain ⟨k,hk⟩ := h
    obtain ⟨F,d,_⟩ := all k hk
    have le := private_site_cap ho hu hn (F:=F) (S.image (middle b i)) (by
      intro x hx
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
      obtain ⟨U,du,mem⟩ := all r hr
      rwa [doubled_unique ho hu hn d du])
    rwa [card_image_of_injOn ((middle_inj hu hi).mono (show (S : Set (Fin n)) ⊆ _ from sub))] at le
  simp [not_nonempty_iff_eq_empty.mp h]

assert_kernel_only exact_contact
assert_kernel_only duplicate_outside
end Zakharov.Lattice
