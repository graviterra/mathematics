import TetraStereo.Combinatorics.PairReduce

/-! # Private sites and parity

An integral point of the same parity as a private site must have its
support inside that site's carrier. At 124 or more vertices a private
site has at most one other integral partner of its parity, even if the
partner is not a vertex.
-/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {x y z : Fin 5 → ℤ}

theorem Site.parity_subset (hx : Site b F x) (hy : Represents b B y)
    (he : parity x = parity y) : B ⊆ F := by
  obtain ⟨A,ha,_,uniq⟩ := hx.private_support
  obtain ⟨T,ht,inc⟩ := (ha.midpoint hy he).extend
  rw [←uniq T (mem_peaks.mp ht) (subset_union_left.trans inc)]
  exact subset_union_right.trans inc

theorem Site.parity_carrier (hx : Site b F x) (hy : Site b G y)
    (he : parity x = parity y) : F = G := by
  obtain ⟨B,hb,_,uniq⟩ := hy.private_support
  exact uniq F hx.peak (hx.parity_subset hb he)

theorem Site.midpoint (hx : Site b F x) (hy : Represents b B y)
    (ne : x ≠ y) (he : parity x = parity y) :
    ∃ z, Site b F z ∧ z ≠ x ∧ z ≠ y ∧ ∀ l, x l + y l = z l + z l := by
  obtain ⟨A,ha,_,uniq⟩ := hx.private_support
  obtain ⟨q,e,hq,large⟩ := parity_midpoint ha hy ne he
  refine ⟨q,⟨hx.peak,A ∪ B,hq,large,fun T ht sub =>
    uniq T ht (subset_union_left.trans sub)⟩,?_,?_,e⟩
  · rintro rfl
    exact ne (funext fun l => by have := e l; omega)
  · rintro rfl
    exact ne (funext fun l => by have := e l; omega)

theorem Site.second_unique (hx : Site b F x) (hy : Site b F y) (hz : Site b F z)
    (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (ny : y ≠ x) (nz : z ≠ x) : y = z := by
  by_contra ne
  have h := private_site_cap ho hu hn {x,y,z} (F:=F) (by
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl <;> assumption)
  simp [ne,ny.symm,nz.symm] at h

theorem Site.parity_inj (hx : Site b F x) (hy : Site b G y)
    (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (he : parity x = parity y) : x = y := by
  have e := hx.parity_carrier hy he
  subst G
  by_contra ne
  obtain ⟨B,hb,_⟩ := hy.private_support
  obtain ⟨_,hz,nx,ny,_⟩ := hx.midpoint hb ne he
  exact ny (hx.second_unique hz hy ho hu hn nx (Ne.symm ne))

theorem Site.parity_partner (hx : Site b F x) (hy : Represents b A y) (hz : Represents b B z)
    (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (ny : y ≠ x) (nz : z ≠ x) (ey : parity x = parity y) (ez : parity x = parity z) :
    y = z := by
  obtain ⟨p,hp,np,_,ep⟩ := hx.midpoint hy ny.symm ey
  obtain ⟨q,hq,nq,_,eq⟩ := hx.midpoint hz nz.symm ez
  have e := hx.second_unique hp hq ho hu hn np nq
  subst q
  exact funext fun l => add_left_cancel ((ep l).trans (eq l).symm)

noncomputable def vertexColor (b : Fin 5 → Row (Fin n)) (c : Fin 5 → Fin 2) :=
  univ.filter (fun i => parity (fun j => b j i) = c)

theorem Site.color_subset (hx : Site b F x) :
    vertexColor b (parity x) ⊆ F := by
  intro i hi
  exact (singleton_subset_iff.mp (hx.parity_subset (pair_vertex b i)
    (mem_filter.mp hi).2.symm))

theorem Site.color_one (hx : Site b F x)
    (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n) :
    (vertexColor b (parity x)).card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => Ten.unit_inj hu ?_
  exact hx.parity_partner (pair_vertex b i) (pair_vertex b j) ho hu hn
    (hx.distinct hu i) (hx.distinct hu j) (mem_filter.mp hi).2.symm (mem_filter.mp hj).2.symm

assert_kernel_only Site.parity_carrier
assert_kernel_only Site.parity_inj
assert_kernel_only Site.parity_partner
assert_kernel_only Site.color_subset
assert_kernel_only Site.color_one
#print axioms Zakharov.Lattice.Site.parity_partner
end Zakharov.Lattice
