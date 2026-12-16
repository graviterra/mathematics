import TetraStereo.Combinatorics.TwoExpose
import TetraStereo.Combinatorics.TwoSite

/-! # Separating the carriers of three private sites

The site q need not have a representation on the entire first carrier.
Use any full-support representation there for perturbations. The separating
reading is zero on every site carried by this support, including q.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

theorem site_expose (hq : Site b F q) (hr : Site b G r) (hs : Site b H s)
    (fg : G ≠ F) (fh : H ≠ F) :
    ∃ f : (Fin 5 → ℤ) → ℤ, (∃ a : ℤ, ∃ u : Fin 5 → ℤ, ∀ x, f x = a + ∑ j, u j * x j) ∧
      (∀ i ∈ F, f (fun j => b j i) = 0) ∧ f q = 0 ∧ 0 < f r ∧ 0 < f s := by
  obtain ⟨z,hz⟩ := hq.peak.1
  obtain ⟨A,ha,_,inc,_⟩ := hq.source
  obtain ⟨B,hb,_,ub⟩ := hr.private_support
  obtain ⟨D,hd,_,ud⟩ := hs.private_support
  obtain ⟨a,u,F0,pr,ps⟩ := expose hq.peak hz hb hd
    (fun i => fg (ub F hq.peak i).symm) (fun i => fh (ud F hq.peak i).symm)
  exact ⟨fun x => a + ∑ j, u j * x j,⟨a,u,fun _ => rfl⟩,F0,expose_value ha inc F0,pr,ps⟩

assert_kernel_only site_expose
#print axioms Zakharov.Lattice.site_expose
end Zakharov.Lattice
