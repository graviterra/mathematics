import TetraStereo.Combinatorics.LowNeighbour
import TetraStereo.Combinatorics.LowPairSupply

/-! # A support holds at most four labels of a large proper color class -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}
variable {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}
open Module


theorem low_block (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (rules : NormalRules b f)
    (pos : ∀ F ∈ nontrivialPeaks b, ∀ i, 0 ≤ valueAt (fun t => b t i) (f F))
    (low : ∀ i ∈ S, normalRank f (incident b i) ≤ 3)
    (uniq : ∀ F ∈ nontrivialPeaks b, ∀ G ∈ nontrivialPeaks b, F ≠ G → (F ∩ G ∩ S).card ≤ 2)
    (sub : S ⊆ vertexColor b c)
    (few : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (incident b i ∩ incident b j).card ≤ 2)
    (hf : F ∈ nontrivialPeaks b) : (F ∩ S).card ≤ 4 := by
  by_contra! many
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (F ∩ S).card by omega)
  obtain ⟨fi,si⟩ := mem_inter.mp hi
  let D := (F ∩ S).erase i
  have big : 4 ≤ D.card := by unfold D; rw [card_erase_of_mem hi]; omega
  have partner (R : Finset (Fin n)) (hr : R ⊆ D) (size : 3 ≤ R.card) :
      ∃ j ∈ R, Site b F (middle b i j) := by
    obtain ⟨j,hj,only⟩ := low_partner rules pos (low i si) uniq hf hi hr size
    obtain ⟨ji,fj⟩ := mem_erase.mp (hr hj)
    refine ⟨j,hj,private_contact hu (sub si) (sub (mem_inter.mp fj).2) ji.symm ?_⟩
    intro G hg
    obtain ⟨mg,gi⟩ := mem_incident.mp (mem_inter.mp hg).1
    exact mem_singleton.mpr (only G mg gi (mem_incident.mp (mem_inter.mp hg).2).2)
  have inc : D ⊆ vertexColor b c := (erase_subset _ _).trans (inter_subset_right.trans sub)
  have inj := (middle_inj hu (sub si)).mono (show (D : Set (Fin n)) ⊆ _ from inc)
  obtain ⟨x,hx,off⟩ : ∃ x ∈ D, ¬ Site b F (middle b i x) := by
    by_contra! all
    have le := private_site_cap ho hu hn (F:=F) (D.image (middle b i)) (by
      intro q hq
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
      exact all x hx)
    rw [card_image_of_injOn inj] at le
    omega
  obtain ⟨xi,fx⟩ := mem_erase.mp hx
  have peak := (mem_nontrivialPeaks.mp hf).1
  obtain ⟨G,hg,fg,h⟩ := contact_shared hu peak (sub si) (inc hx) xi.symm fi
    (mem_inter.mp fx).1 (few i si x (mem_inter.mp fx).2 xi.symm) off
  have uq := (shared_counts ho hu hn peak hg fg h).2.1
  obtain ⟨j,hj,pj⟩ := partner D (Finset.Subset.refl _) (by omega)
  obtain ⟨k,hk,pk⟩ := partner (D.erase j) (erase_subset _ _) (by rw [card_erase_of_mem hj]; omega)
  exact (mem_erase.mp hk).1 (inj (mem_of_mem_erase hk) hj (uq.unique pk pj))

assert_kernel_only low_block
#print axioms Zakharov.Lattice.low_block
end Zakharov.Lattice
