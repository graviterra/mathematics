import TetraStereo.Combinatorics.LowPairPoint

/-! # Parity cost of two distinct shared sites

If their parities agree, at most one vertex shares this parity. Otherwise
at most two vertices use either parity. These colors cannot coincide
with any of the private site reservations.
-/
namespace Zakharov.Lattice
open Finset Family
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F G A B : Finset (Fin n)}
  {x y : Fin 5 → ℤ}

theorem Shared.vertex_budget (hx : Shared b F G x) (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hf : Peak b F) (hg : Peak b G) (fg : F ≠ G) (S : Finset (Fin 5 → ℤ))
    (rep : ∀ y ∈ S, ∃ D, Represents b D y) (ne : ∀ y ∈ S, y ≠ x)
    (same : ∀ y ∈ S, parity y = parity x)
    (extra : ∀ y ∈ S, ∀ i, (fun j => b j i) ≠ y) :
    (vertexColor b (parity x)).card + S.card ≤ 2 := by
  let v : Fin n → Fin 5 → ℤ := fun i j => b j i
  let T := (vertexColor b (parity x)).image v
  have disj : Disjoint T S := by
    apply disjoint_left.mpr
    intro z hz hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact extra _ hs i rfl
  have size : T.card = (vertexColor b (parity x)).card :=
    card_image_of_injective _ (Ten.unit_inj hu)
  rw [← size,← card_union_of_disjoint disj]
  apply hx.parity_cap ho hu hn hf hg fg
  · intro z hz
    rcases mem_union.mp hz with ht|hs
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact ⟨_,pair_vertex b i⟩
    exact rep _ hs
  · intro z hz
    rcases mem_union.mp hz with ht|hs
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact hx.distinct hu i
    exact ne _ hs
  intro z hz
  rcases mem_union.mp hz with ht|hs
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hi).2
  exact same _ hs

theorem Shared.color_two (hx : Shared b F G x) (ho : HollowImage b)
    (hu : UnitConfig (fun i j => b j i)) (hn : 124 ≤ n)
    (hf : Peak b F) (hg : Peak b G) (fg : F ≠ G) :
    (vertexColor b (parity x)).card ≤ 2 := by
  simpa using hx.vertex_budget ho hu hn hf hg fg ∅ (by simp) (by simp) (by simp) (by simp)

theorem shared_color_cost (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (hn : 124 ≤ n) (hf : Peak b F) (hg : Peak b G) (fg : F ≠ G) (hx : Shared b F G x)
    (ha : Peak b A) (hb : Peak b B) (ab : A ≠ B) (hy : Shared b A B y) (ne : x ≠ y) :
    (∃ c, NoPrivate b c ∧ (vertexColor b c).card ≤ 1) ∨
    (∃ c d, c ≠ d ∧ NoPrivate b c ∧ NoPrivate b d ∧
      (vertexColor b c).card ≤ 2 ∧ (vertexColor b d).card ≤ 2) := by
  have free := hx.no_private ho hu hn hf hg fg
  by_cases eq : parity x = parity y
  · refine .inl ⟨parity x,free,?_⟩
    have fresh := hy.distinct hu
    obtain ⟨D,rep,_⟩ := hy
    have budget := hx.vertex_budget ho hu hn hf hg fg {y}
      (by simpa using (show ∃ D, Represents b D y from ⟨D,rep⟩))
      (by simpa using ne.symm) (by simpa using eq.symm) (by simpa using fresh)
    rw [card_singleton] at budget
    omega
  exact .inr ⟨parity x,parity y,eq,free,hy.no_private ho hu hn ha hb ab,
    hx.color_two ho hu hn hf hg fg,hy.color_two ho hu hn ha hb ab⟩

assert_kernel_only Shared.vertex_budget
assert_kernel_only Shared.color_two
assert_kernel_only shared_color_cost
#print axioms Zakharov.Lattice.shared_color_cost
end Zakharov.Lattice
