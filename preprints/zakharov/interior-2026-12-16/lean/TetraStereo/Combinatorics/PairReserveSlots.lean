import TetraStereo.Combinatorics.PairReserve

/-! # An empty color or two singletons at every nontrivial carrier

When both colors occur at vertices, the two private sites on this carrier
must be the exact trisection points of the segment between these vertices.
The colors reserved for different carriers are disjoint.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G : Finset (Fin n)}
  {x y : Fin 5 → ℤ} {i j : Fin n}

theorem Site.trisect (hx : Site b F x) (hy : Site b F y) (ne : x ≠ y)
    (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hi : i ∈ vertexColor b (parity x)) (hj : j ∈ vertexColor b (parity y)) :
    i ≠ j ∧ i ∈ F ∧ j ∈ F ∧
    ∀ l, 3 * x l = b l i + 2 * b l j ∧ 3 * y l = 2 * b l i + b l j := by
  have ex := (mem_filter.mp hi).2
  have ey := (mem_filter.mp hj).2
  obtain ⟨p,hp,np,_,ep⟩ := hx.midpoint (pair_vertex b i) (hx.distinct hu i).symm ex.symm
  obtain ⟨q,hq,nq,_,eq⟩ := hy.midpoint (pair_vertex b j) (hy.distinct hu j).symm ey.symm
  have py := hx.second_unique hp hy ho hu hn np ne.symm
  have qx := hy.second_unique hq hx ho hu hn nq ne
  subst p q
  refine ⟨?_,hx.color_subset hi,hy.color_subset hj,fun l => ?_⟩
  · rintro rfl
    exact ne (hx.parity_inj hy ho hu hn (ex.symm.trans ey))
  · have := ep l
    have := eq l
    omega

theorem Site.reservation (hx : Site b F x)
    (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n) :
    (∃ z, Site b F z ∧ vertexColor b (parity z) = ∅) ∨
    (∃ y i j, Site b F y ∧ parity x ≠ parity y ∧
      vertexColor b (parity x) = {i} ∧ vertexColor b (parity y) = {j} ∧
      i ≠ j ∧ i ∈ F ∧ j ∈ F ∧
      ∀ l, 3 * x l = b l i + 2 * b l j ∧ 3 * y l = 2 * b l i + b l j) := by
  by_cases a : vertexColor b (parity x) = ∅
  · exact .inl ⟨x,hx,a⟩
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr a
  obtain ⟨y,hy,ne,_⟩ := hx.midpoint (pair_vertex b i) (hx.distinct hu i).symm
    (mem_filter.mp hi).2.symm
  by_cases c : vertexColor b (parity y) = ∅
  · exact .inl ⟨y,hy,c⟩
  obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr c
  have one {S : Finset (Fin n)} {l : Fin n} (hl : l ∈ S) (hs : S.card ≤ 1) :
      S = {l} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hl) (by simpa using hs)).symm
  exact .inr ⟨y,i,j,hy,fun e => ne.symm (hx.parity_inj hy ho hu hn e),
    one hi (hx.color_one ho hu hn),one hj (hy.color_one ho hu hn),
    hx.trisect hy ne.symm ho hu hn hi hj⟩

def Reservation (b : Fin 5 → Row (Fin n)) (F : Finset (Fin n))
    (S : Finset (Fin 5 → Fin 2)) : Prop :=
  (∀ c ∈ S, ∃ x, Site b F x ∧ parity x = c) ∧
  ((S.card = 1 ∧ ∀ c ∈ S, vertexColor b c = ∅) ∨
    (S.card = 2 ∧ ∀ c ∈ S, (vertexColor b c).card = 1))

theorem reserve_peak (hf : Peak b F) (size : 1 < F.card)
    (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n) :
    ∃ S, Reservation b F S := by
  obtain ⟨x,rep⟩ := hf.1
  have hx := full_site hf rep size
  rcases hx.reservation ho hu hn with ⟨z,hz,e⟩ | ⟨y,i,j,hy,ne,ex,ey,_⟩
  · refine ⟨{parity z},?_,.inl ⟨card_singleton _,?_⟩⟩
    · intro c hc
      exact ⟨z,hz,(mem_singleton.mp hc).symm⟩
    · simpa using e
  · refine ⟨{parity x,parity y},?_,.inr ⟨by simp [ne],?_⟩⟩
    · intro c hc
      rcases mem_insert.mp hc with rfl|h
      · exact ⟨x,hx,rfl⟩
      exact ⟨y,hy,(mem_singleton.mp h).symm⟩
    · simp [ex,ey]

theorem Reservation.disjoint {S T : Finset (Fin 5 → Fin 2)}
    (h : Reservation b F S) (g : Reservation b G T) (ne : F ≠ G) : Disjoint S T := by
  refine disjoint_left.mpr fun c hc hd => ?_
  obtain ⟨x,hx,ex⟩ := h.1 c hc
  obtain ⟨y,hy,ey⟩ := g.1 c hd
  exact ne (hx.parity_carrier hy (ex.trans ey.symm))

assert_kernel_only Site.trisect
assert_kernel_only Site.reservation
assert_kernel_only reserve_peak
assert_kernel_only Reservation.disjoint
#print axioms Zakharov.Lattice.reserve_peak
end Zakharov.Lattice
