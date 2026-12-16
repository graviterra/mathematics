import TetraStereo.Combinatorics.SlotDuplicate

/-! # Large collections of small pairwise contacts have distinct patterns -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}


theorem pattern_cap (hu : UnitConfig (fun i j => b j i))
    (d : 3 ≤ degree b i) (same : ∀ j ∈ S, incident b j = incident b i) :
    S.card ≤ 4 := by
  obtain ⟨D,sub,sz⟩ := exists_subset_card_eq (show 3 ≤ (incident b i).card from d)
  obtain ⟨F,G,H,fg,fh,gh,rfl⟩ := card_eq_three.mp sz
  have peak (U) (h : U ∈ ({F,G,H} : Finset _)) : Peak b U :=
    (mem_nontrivialPeaks.mp (mem_incident.mp (sub h)).1).1
  have le : S ⊆ F ∩ G ∩ H := by
    intro j hj
    have hit (U) (h : U ∈ ({F,G,H} : Finset _)) : j ∈ U :=
      (mem_incident.mp (show U ∈ incident b j by rw [same j hj]; exact sub h)).2
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hit F (by simp),hit G (by simp)⟩,hit H (by simp)⟩
  exact (card_le_card le).trans
    (triple_cap hu (peak F (by simp)) (peak G (by simp)) (peak H (by simp)) fg fh gh)

theorem pattern_inj (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (sub : S ⊆ vertexColor b c) (large : 5 ≤ S.card) (deg : ∀ i ∈ S, 3 ≤ degree b i)
    (meet : ∀ i ∈ S, ∀ j ∈ S, incident b i ≠ incident b j →
      (incident b i ∩ incident b j).card ≤ 2) :
    Set.InjOn (incident b) ↑S := by
  intro i hi j hj eq
  by_contra ij
  let U := S.filter (fun k => incident b k = incident b i)
  have us : U ⊆ S := filter_subset _ _
  have outside (k) (hk : k ∈ S \ U) : k ≠ i ∧ k ≠ j ∧
      (incident b k ∩ incident b i).card ≤ 2 := by
    obtain ⟨m,no⟩ := mem_sdiff.mp hk
    have ne : incident b k ≠ incident b i := fun h => no (mem_filter.mpr ⟨m,h⟩)
    exact ⟨by rintro rfl; exact ne rfl,by rintro rfl; exact ne eq.symm,meet k m i hi ne⟩
  have small := duplicate_outside ho hu hn (sub hi) (sub hj) ij eq
    (sdiff_subset.trans sub) outside
  have same (k) (h : k ∈ U) : incident b k = incident b i := (mem_filter.mp h).2
  have cap := pattern_cap hu (deg i hi) same
  obtain ⟨k,hk⟩ := sdiff_nonempty_of_card_lt_card (show U.card < S.card by omega)
  obtain ⟨ki,kj,few⟩ := outside k hk
  obtain ⟨F,_,mark⟩ := duplicate_contact ho hu hn (sub hi) (sub hj)
    (sub (mem_sdiff.mp hk).1) ij ki kj eq few
  have hit : incident b k ∩ incident b i ⊆ {F} := by
    obtain ⟨A,ra,_,all⟩ := mark.private_support
    obtain ⟨rep,_⟩ := contact_rep hu (sub hi) (sub (mem_sdiff.mp hk).1) ki.symm
    intro V hV
    obtain ⟨vk,vi⟩ := mem_inter.mp hV
    have pv := (mem_nontrivialPeaks.mp (mem_incident.mp vi).1).1
    have inc := transfer_rep pv rep ra (union_subset
      (singleton_subset_iff.mpr (mem_incident.mp vi).2)
      (singleton_subset_iff.mpr (mem_incident.mp vk).2))
    exact mem_singleton.mpr (all V pv inc)
  have co := sub (mem_sdiff.mp hk).1
  have d := private_site_cap ho hu hn (F:=F) (U.image (middle b k)) (by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    have kr : k ≠ r := by rintro rfl; exact (mem_sdiff.mp hk).2 hr
    exact private_contact hu co (sub (us hr)) kr (by rwa [same r hr]))
  rw [card_image_of_injOn ((middle_inj hu co).mono
    (show (U : Set (Fin n)) ⊆ _ from us.trans sub))] at d
  have := card_sdiff_add_card_eq_card us
  omega

assert_kernel_only pattern_cap
assert_kernel_only pattern_inj
end Zakharov.Lattice
