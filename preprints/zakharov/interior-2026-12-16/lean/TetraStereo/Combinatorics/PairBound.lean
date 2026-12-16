import TetraStereo.Combinatorics.PairCut
import TetraStereo.Combinatorics.PairProject

/-! # At most one site with exactly two prescribed maximal carriers

Whenever a point is shared by exactly two maximal supports, each support
has precisely one private site. All three singleton conclusions follow
from one cap on the combined population of either side.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}

variable (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hf : Peak b F) (hg : Peak b G)

include ho hu hn hf hg

theorem no_three_paired (meet : ∃ i, i ∈ F ∧ i ∈ G)
    {z : Fin 3 → Fin 5 → ℤ} (hq : ∀ i, Paired b F G (z i)) :
    ¬Function.Injective z := by
  intro hz
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨N,hN⟩ := pair_good ho hu hf hq hz 0
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (N+4)
  letI := Fact.mk pr
  obtain ⟨hv,a,u,r,cut,zero,proj,inj⟩ := hN p (by omega) pr
  obtain ⟨w,hw,i,ne⟩ := three_depend hv z hn
  exact ne (three_restrict proj inj hw (pair_cut (by omega) (by omega) ho hv hf hg
    meet cut zero (fun j => (hq j).carried) hw) i)

theorem paired_cap (meet : ∃ i, i ∈ F ∧ i ∈ G)
    (S : Finset (Fin 5 → ℤ)) (hq : ∀ q ∈ S, Paired b F G q) : S.card ≤ 2 := by
  by_contra! h
  let e : Fin 3 ↪ ↥S := (Fin.castLEEmb (show 3 ≤ S.card by omega)).trans S.equivFin.symm.toEmbedding
  exact no_three_paired ho hu hn hf hg meet (z:=fun i => (e i).val)
    (fun i => hq _ (e i).property) (fun _ _ he => e.injective (Subtype.ext he))

theorem paired_dichotomy (ne : F ≠ G) (x : Shared b F G q) (y : Site b F r)
    (z : Paired b F G s) : s = q ∨ s = r := by
  have qr : q ≠ r := by rintro rfl; exact x.not_private hg ne y
  have cap := paired_cap ho hu hn hf hg x.meet {s,q,r} (by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact z
    · exact x.left
    · exact y.paired G)
  by_contra! h
  simp [h.1,h.2,qr] at cap

theorem shared_private_unique (ne : F ≠ G) (x : Shared b F G q) : ∃! r, Site b F r := by
  have shared := x
  obtain ⟨A,_,large,af,_⟩ := x
  have big := lt_of_lt_of_le large (card_le_card af)
  obtain ⟨r,rep⟩ := hf.1
  have y := full_site hf rep big
  refine ⟨r,y,fun t ht => ?_⟩
  rcases paired_dichotomy ho hu hn hf hg ne shared y (ht.paired G) with e|e
  · exact (shared.not_private hg ne (e ▸ ht)).elim
  exact e

theorem shared_unique (ne : F ≠ G) (x : Shared b F G q) (y : Shared b F G r) :
    r = q := by
  obtain ⟨s,hs,_⟩ := shared_private_unique ho hu hn hf hg ne x
  rcases paired_dichotomy ho hu hn hf hg ne x hs y.left with e|e
  · exact e
  exact (y.not_private hg ne (e.symm ▸ hs)).elim

theorem shared_counts (ne : F ≠ G) (x : Shared b F G q) :
    (∃! r, Shared b F G r) ∧ (∃! r, Site b F r) ∧ (∃! r, Site b G r) :=
  ⟨⟨q,x,fun _ y => shared_unique ho hu hn hf hg ne x y⟩,
    shared_private_unique ho hu hn hf hg ne x,
    shared_private_unique ho hu hn hg hf ne.symm x.symm⟩

assert_kernel_only paired_cap
assert_kernel_only shared_counts
#print axioms Zakharov.Lattice.shared_counts
end Zakharov.Lattice
