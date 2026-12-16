import TetraStereo.Combinatorics.ThreeRestrict
import TetraStereo.Combinatorics.ThreeReduction

/-! # Two private lattice points per maximal support at 124 vertices

A site is an integral point with at least one nonsingleton representation
contained in just one maximal viable support. The vertices and the three
extra points are projected together, with injectivity proved after reduction.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F : Finset (Fin n)}

theorem Site.carried {q : Fin 5 → ℤ} (h : Site b F q) : Carried b F q := by
  obtain ⟨A,rep,_,_,inc⟩ := h.source
  exact ⟨A,rep,fun T ht => inc T ht.1⟩

theorem no_three_private (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) {z : Fin 3 → Fin 5 → ℤ} (hq : ∀ j, Site b F (z j)) :
    ¬Function.Injective z := by
  intro hz
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨p,r,pr,hp,hv,proj,inj⟩ := three_reduction ho hu hq hz
  letI := Fact.mk pr
  exact three_escape ho hn hp hv (hq 0).peak (fun i => (hq i).carried) proj inj

theorem private_site_cap (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (S : Finset (Fin 5 → ℤ)) (hq : ∀ q ∈ S, Site b F q) :
    S.card ≤ 2 := by
  by_contra! h
  let e : Fin 3 ↪ ↥S := (Fin.castLEEmb (show 3 ≤ S.card by omega)).trans S.equivFin.symm.toEmbedding
  exact no_three_private ho hu hn (z:=fun i => (e i).val)
    (fun i => hq _ (e i).property) (fun _ _ he => e.injective (Subtype.ext he))

theorem full_site_cap (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (hf : Peak b F) (hs : 1 < F.card)
    (S : Finset (Fin 5 → ℤ)) (hq : ∀ q ∈ S, Represents b F q) : S.card ≤ 2 :=
  private_site_cap ho hu hn S (fun q h => full_site hf (hq q h) hs)

assert_kernel_only no_three_private
assert_kernel_only private_site_cap
assert_kernel_only full_site_cap
#print axioms Zakharov.Lattice.private_site_cap
end Zakharov.Lattice
