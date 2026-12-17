import TetraStereo.Combinatorics.TernaryCount

/-! # Equality at 138 forces the entire lattice palette and isolates a face

A ticket assigns a residue to a vertex. The budget below requires a ticket
only for a chosen point carried by the specified face, except its center.
There is no bound on the total number of lattice points. -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B Q : Finset (Fin n)}
  {x y q z : Fin 5 → ℤ}
  {P : Finset (Space 3 5)} {r : Space 3 5}

structure TernaryAt (b : Fin 5 → Row (Fin n)) (F : Finset (Fin n)) (q : Fin 5 → ℤ)
    (P : Finset (Space 3 5)) (ticket : Fin n → Space 3 5) (read : Space 3 5 → Fin 5 → ℤ) : Prop where
  site : Site b F q
  one : ∀ z, Site b F z → z = q
  mem : point 3 q ∈ P
  ok : ∀ s ∈ P, point 3 (read s) = s ∧ ∃ A, Represents b A (read s)
  budget : ∀ s ∈ P, s ≠ point 3 q → ∀ A, Represents b A (read s) → A ⊆ F →
    s ∈ F.image ticket

namespace TernaryAt
variable {ticket : Fin n → Space 3 5} {read : Space 3 5 → Fin 5 → ℤ}
  (h : TernaryAt b F q P ticket read)
include h

theorem sub : forced3 q P ⊆ F.image ticket := by
  intro s hs
  obtain ⟨ne,hp,_⟩ := mem_forced3.mp hs
  obtain ⟨eq,A,ha⟩ := h.ok s hp
  exact h.budget s hp ne A ha (forced3_isolated h.site h.one read h.ok hs ha eq).1

theorem bound : 2 * P.card ≤ 244 + F.card :=
  (forced3_bound q P).trans (Nat.add_le_add_left ((card_le_card h.sub).trans card_image_le) _)

theorem saturates (cap : F.card ≤ 32) (big : 138 ≤ P.card) :
    P.card = 138 ∧ F.card = 32 ∧ forced3 q P = F.image ticket := by
  have le := h.bound
  have mx : (F.image ticket).card ≤ F.card := card_image_le
  have lo := forced3_bound q P
  exact ⟨by omega, by omega, eq_of_subset_of_card_le h.sub (by omega)⟩

theorem rigid (cap : F.card ≤ 32) (big : 138 ≤ P.card)
    {i : Fin n} (hi : i ∈ F) (ha : Represents b A x) (eq : point 3 x = ticket i) :
    A ⊆ F ∧ x = read (ticket i) := by
  have mem : ticket i ∈ forced3 q P := by
    rw [(h.saturates cap big).2.2]
    exact mem_image_of_mem _ hi
  exact forced3_isolated h.site h.one read h.ok mem ha eq

theorem full (cap : F.card ≤ 32) (big : 138 ≤ P.card)
    (ha : Represents b A x) : point 3 x ∈ P := by
  by_contra miss
  let s := point 3 x
  let R := insert s P
  have hr : R.card = P.card + 1 := card_insert_of_notMem miss
  have sub' : forced3 q R ⊆ insert s (F.image ticket) := by
    intro t ht
    obtain ⟨ne,mem,ref⟩ := mem_forced3.mp ht
    rcases mem_insert.mp mem with e|hp
    · exact mem_insert.mpr (.inl e)
    refine mem_insert.mpr (.inr ?_)
    rcases mem_insert.mp ref with e|ref'
    · obtain ⟨eq,B,hb⟩ := h.ok t hp
      have ab := ternary_reflection h.site h.one hb ha (by rw [eq]; exact e)
      exact h.budget t hp ne B hb ab.1
    exact h.sub (mem_forced3.mpr ⟨ne,hp,ref'⟩)
  have le := (card_le_card sub').trans (card_insert_le s (F.image ticket))
  have mx : (F.image ticket).card ≤ F.card := card_image_le
  have lo := forced3_bound q R
  omega

end TernaryAt

assert_kernel_only TernaryAt.sub
assert_kernel_only TernaryAt.bound
assert_kernel_only TernaryAt.saturates
assert_kernel_only TernaryAt.rigid
assert_kernel_only TernaryAt.full
#print axioms Zakharov.Lattice.TernaryAt.full
end Zakharov.Lattice
