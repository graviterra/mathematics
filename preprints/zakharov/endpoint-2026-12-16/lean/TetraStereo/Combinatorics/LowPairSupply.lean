import TetraStereo.Combinatorics.LowPair

/-! # A four-vertex family on one carrier supplies two shared points

Fix one vertex and use its three distinct midpoints with the others.
The private cap gives a first shared midpoint. Its existence makes the
private point unique and forces a second shared midpoint.
-/
namespace Zakharov.Lattice
open Finset Family
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F S : Finset (Fin n)}
  {i j : Fin n} {c : Fin 5 → Fin 2}

theorem contact_shared (hu : UnitConfig (fun i j => b j i)) (hf : Peak b F)
    (hi : i ∈ vertexColor b c) (hj : j ∈ vertexColor b c) (ij : i ≠ j)
    (fi : i ∈ F) (fj : j ∈ F) (few : (incident b i ∩ incident b j).card ≤ 2)
    (not_private : ¬ Site b F (middle b i j)) :
    ∃ G, Peak b G ∧ F ≠ G ∧ Shared b F G (middle b i j) := by
  have hit := incident_both hf ij
    (union_subset (singleton_subset_iff.mpr fi) (singleton_subset_iff.mpr fj))
  have two : (incident b i ∩ incident b j).card = 2 := by
    by_contra ne
    have one : (incident b i ∩ incident b j).card ≤ 1 := by omega
    exact not_private (private_contact hu hi hj ij
      (fun _ h => mem_singleton.mpr (card_le_one.mp one _ h _ hit)))
  obtain ⟨G,hg,gf⟩ := exists_mem_ne (show 1 < (incident b i ∩ incident b j).card by omega) F
  have eq : {F,G} = incident b i ∩ incident b j := by
    apply eq_of_subset_of_card_le (insert_subset hit (singleton_subset_iff.mpr hg))
    simp [two,gf.symm]
  exact ⟨G,(mem_nontrivialPeaks.mp (mem_incident.mp (mem_inter.mp hg).1).1).1,
    gf.symm,exact_contact hu hi hj ij eq.symm⟩

theorem shared_supply (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (hf : Peak b F) (sub : S ⊆ vertexColor b c) (inside : S ⊆ F)
    (big : 4 ≤ S.card)
    (few : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (incident b i ∩ incident b j).card ≤ 2) :
    (∃ c, NoPrivate b c ∧ (vertexColor b c).card ≤ 1) ∨
    (∃ c d, c ≠ d ∧ NoPrivate b c ∧ NoPrivate b d ∧
      (vertexColor b c).card ≤ 2 ∧ (vertexColor b d).card ≤ 2) := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  let D := S.erase i
  have size : 3 ≤ D.card := by
    rw [show D.card = _ from card_erase_of_mem hi]
    omega
  have get (j : Fin n) (hj : j ∈ D) (off : ¬ Site b F (middle b i j)) :
      ∃ G, Peak b G ∧ F ≠ G ∧ Shared b F G (middle b i j) := by
    obtain ⟨ji,mem⟩ := mem_erase.mp hj
    exact contact_shared hu hf (sub hi) (sub mem) ji.symm (inside hi) (inside mem)
      (few i hi j mem ji.symm) off
  have inc : D ⊆ vertexColor b c := (erase_subset _ _).trans sub
  have inj := (middle_inj hu (sub hi)).mono (show (D : Set (Fin n)) ⊆ _ from inc)
  obtain ⟨j,hj,out⟩ : ∃ j ∈ D, ¬ Site b F (middle b i j) := by
    by_contra! all
    have le := private_site_cap ho hu hn (F:=F) (D.image (middle b i)) (by
      intro x hx
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      exact all k hk)
    rw [card_image_of_injOn inj] at le
    omega
  obtain ⟨G,hg,fg,x⟩ := get j hj out
  have uq := (shared_counts ho hu hn hf hg fg x).2.1
  obtain ⟨k,hk,off⟩ : ∃ k ∈ D.erase j, ¬ Site b F (middle b i k) := by
    by_contra! all
    have one : (D.erase j).card ≤ 1 := card_le_one.mpr fun a ha d hd =>
      inj (erase_subset _ _ ha) (erase_subset _ _ hd) (uq.unique (all a ha) (all d hd))
    rw [card_erase_of_mem hj] at one
    omega
  obtain ⟨kj,mem⟩ := mem_erase.mp hk
  obtain ⟨H,hh,fh,y⟩ := get k mem off
  exact shared_color_cost ho hu hn hf hg fg x hf hh fh y (inj.ne hj mem kj.symm)

assert_kernel_only contact_shared
assert_kernel_only shared_supply
#print axioms Zakharov.Lattice.shared_supply
end Zakharov.Lattice
