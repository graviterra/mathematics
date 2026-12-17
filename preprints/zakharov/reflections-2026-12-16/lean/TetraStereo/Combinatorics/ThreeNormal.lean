import TetraStereo.Combinatorics.TwoExpose
import TetraStereo.Combinatorics.TwoSite

/-! # One integral normal for a carrier and its marked sites

An integral average with full support would contradict hollowness.
Expose the carrier against a peak through any missing label. The same
reading then vanishes on every mark represented inside the carrier.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F : Finset (Fin n)}

theorem three_normal {z : Fin 3 → Fin 5 → ℤ} (ho : HollowImage b)
    (hq : ∀ j, Site b F (z j)) :
    ∃ (a : ℤ) (u : Fin 5 → ℤ) (k : Fin 5), u k ≠ 0 ∧
      (∀ i ∈ F, a + ∑ j, u j * b j i = 0) ∧
      (∀ l, a + ∑ j, u j * z l j = 0) := by
  have peak := (hq 0).peak
  obtain ⟨q,hqF⟩ := peak.1
  obtain ⟨i,hi⟩ : ∃ i, i ∉ F := by
    by_contra! all
    exact ho.proper peak.1 (eq_univ_of_forall all)
  obtain ⟨G,hG,ig⟩ := label_peak b i
  obtain ⟨r,hr⟩ := (mem_peaks.mp hG).1
  have out : ¬ G ⊆ F := fun sub => hi (sub ig)
  obtain ⟨a,u,zero,pos,_⟩ := expose peak hqF hr hr out out
  have marks (l) : a + ∑ j, u j * z l j = 0 := by
    obtain ⟨_,rep,_,sub,_⟩ := (hq l).source
    exact expose_value rep sub zero
  obtain ⟨k,nz⟩ : ∃ k, u k ≠ 0 := by
    by_contra! none
    have az : a = 0 := by simpa [none] using marks 0
    simp [none,az] at pos
  exact ⟨a,u,k,nz,zero,marks⟩

assert_kernel_only three_normal
#print axioms Zakharov.Lattice.three_normal
end Zakharov.Lattice
