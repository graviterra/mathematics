import TetraStereo.Combinatorics.LowFan

/-! # Through any fixed label, at most two partners can share a second support -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable {i j k : Fin n} {c : Fin 5 → Fin 2} {S : Finset (Fin n)}
variable {f : Finset (Fin n) → Form5} {T : ClassSpace b →ₗ[ℚ] Quartic5}
open Module


theorem low_partner {D : Finset (Fin n)}
    (rules : NormalRules b f)
    (pos : ∀ F ∈ nontrivialPeaks b, ∀ i, 0 ≤ valueAt (fun t => b t i) (f F))
    (low : normalRank f (incident b i) ≤ 3)
    (uniq : ∀ F ∈ nontrivialPeaks b, ∀ G ∈ nontrivialPeaks b, F ≠ G → (F ∩ G ∩ S).card ≤ 2)
    (hf : F ∈ nontrivialPeaks b) (hi : i ∈ F ∩ S)
    (sub : D ⊆ (F ∩ S).erase i) (big : 3 ≤ D.card) :
    ∃ j ∈ D, ∀ G ∈ nontrivialPeaks b, i ∈ G → j ∈ G → G = F := by
  by_contra! all
  have get (j : Fin n) (hj : j ∈ D) :
      ∃ G ∈ incident b i, F ≠ G ∧ j ∈ G ∧ ∀ k ∈ D, j ≠ k → k ∉ G := by
    obtain ⟨G,hg,gi,gj,gf⟩ := all j hj
    refine ⟨G,mem_incident.mpr ⟨hg,gi⟩,gf.symm,gj,?_⟩
    intro k hk jk gk
    obtain ⟨ji,fj⟩ := mem_erase.mp (sub hj)
    obtain ⟨ki,fk⟩ := mem_erase.mp (sub hk)
    have m (l) (fl : l ∈ F ∩ S) (gl : l ∈ G) : l ∈ F ∩ G ∩ S :=
      mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp fl).1,gl⟩,(mem_inter.mp fl).2⟩
    have le := (card_le_card (insert_subset (m i hi gi) (insert_subset (m j fj gj)
      (singleton_subset_iff.mpr (m k fk gk))))).trans (uniq F hf G hg gf.symm)
    simp [ji.symm,ki.symm,jk] at le
  obtain ⟨R,sr,three⟩ := exists_subset_card_eq big
  obtain ⟨j,k,l,jk,jl,kl,rfl⟩ := card_eq_three.mp three
  have hj : j ∈ D := sr (by simp)
  have hk : k ∈ D := sr (by simp)
  have hl : l ∈ D := sr (by simp)
  obtain ⟨G,mg,fg,gj,outG⟩ := get j hj
  obtain ⟨H,mh,fh,hk',outH⟩ := get k hk
  obtain ⟨A,ma,_,al,outA⟩ := get l hl
  have hit (x) (hx : x ∈ D) := (mem_inter.mp (mem_of_mem_erase (sub hx))).1
  exact fan_impossible rules pos low (mem_incident.mpr ⟨hf,(mem_inter.mp hi).1⟩)
    mg mh ma fg fh (hit _ hj) (hit _ hk) (hit _ hl)
    gj (outG k hk jk) (outG l hl jl) (outH j hj jk.symm) hk' (outH l hl kl)
    (outA j hj jl.symm) (outA k hk kl.symm) al

assert_kernel_only low_partner
#print axioms Zakharov.Lattice.low_partner
end Zakharov.Lattice
