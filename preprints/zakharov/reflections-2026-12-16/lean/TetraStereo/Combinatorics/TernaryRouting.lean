import TetraStereo.Combinatorics.TernaryShift
import TetraStereo.Combinatorics.GeoTenLink

/-! # Which assignments can evade reflection at saturation?

The four alternatives cover self-assignment, a child in a star of
equal residues, a carrier outside the face, and a binary color with a
witness whose carriers all have a local ternary budget. -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B Q : Finset (Fin n)}
  {x y q z : Fin 5 → ℤ}
  {P : Finset (Space 3 5)} {r : Space 3 5}

def Routed3 (b : Fin 5 → Row (Fin n)) (F : Finset (Fin n))
    (P : Finset (Space 3 5)) (ticket : Fin n → Space 3 5)
    (read : Space 3 5 → Fin 5 → ℤ) (i : Fin n) : Prop :=
  ticket i = cloud 3 b i ∨
  (∃ j, ticket j = cloud 3 b i ∧
    ∀ A, Represents b A (read (ticket i)) → A ⊆ F → j ∈ F) ∨
  (∃ A, Represents b A (read (ticket i)) ∧ ¬ A ⊆ F) ∨
  (∃ y B, Represents b B y ∧ parity (fun l => b l i) = parity y ∧
    ∀ G, Peak b G → B ⊆ G → G.card ≤ 32 ∧ ∃ z, TernaryAt b G z P ticket read)

namespace TernaryAt
variable {ticket : Fin n → Space 3 5} {read : Space 3 5 → Fin 5 → ℤ}
  (h : TernaryAt b F q P ticket read)
include h

theorem routed_read (cap : F.card ≤ 32) (big : 138 ≤ P.card) {i : Fin n} (hi : i ∈ F)
    (route : Routed3 b F P ticket read i) : read (cloud 3 b i) = fun l => b l i := by
  have mem : ticket i ∈ forced3 q P := by
    rw [(h.saturates cap big).2.2]
    exact mem_image_of_mem _ hi
  obtain ⟨eq,D,rep⟩ := h.ok _ (mem_forced3.mp mem).2.1
  have inc := (h.rigid cap big hi rep eq).1
  rcases route with self|⟨j,tj,keep⟩|⟨A,ha,off⟩|⟨y,B,hb,par,witness⟩
  · rw [←self]
    exact (h.rigid cap big hi (pair_vertex b i) self.symm).2.symm
  · rw [←tj]
    exact (h.rigid cap big (keep D rep inc) (pair_vertex b i) tj.symm).2.symm
  · exact (off (transfer_rep h.site.peak rep ha inc)).elim
  · exact h.color_read big cap (pair_vertex b i) hb par witness

theorem routed_limit (ho : HollowImage b) (hu : UnitConfig (fun i j => b j i))
    (cap : F.card ≤ 32) (E : Finset (Fin n)) (err : E.card ≤ 4)
    (routes : ∀ i ∈ F \ E, Routed3 b F P ticket read i) : P.card ≤ 137 := by
  by_contra! big
  have nf := (h.saturates cap big).2.1
  have le := h.old_limit ho hu (by omega)
  have mx : (forced3 q P).card ≤ 32 :=
    (card_le_card h.sub).trans (card_image_le.trans cap)
  have inj : Set.InjOn (cloud 3 b) (↑(F \ E) : Set (Fin n)) := by
    intro i hi j hj eq
    have ix := h.routed_read cap big (mem_sdiff.mp hi).1 (routes i hi)
    have jx := h.routed_read cap big (mem_sdiff.mp hj).1 (routes j hj)
    exact Ten.unit_inj hu (ix.symm.trans ((congrArg read eq).trans jx))
  have sub : (F \ E).image (cloud 3 b) ⊆ forced3 q P ∩ F.image (cloud 3 b) := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    have mem := (mem_sdiff.mp hi).1
    refine mem_inter.mpr ⟨?_,mem_image_of_mem _ mem⟩
    rw [(h.saturates cap big).2.2]
    have ne : cloud 3 b i ≠ point 3 q := fun e =>
      h.site.distinct hu i (h.at_center (pair_vertex b i) e)
    apply h.budget _ (h.full cap big (pair_vertex b i)) ne {i}
    · change Represents b {i} (read (cloud 3 b i))
      rw [h.routed_read cap big mem (routes i hi)]
      exact pair_vertex b i
    · exact singleton_subset_iff.mpr mem
  have count := card_le_card sub
  rw [card_image_of_injOn inj] at count
  have size := card_sdiff_add_card_inter F E
  have ov : (F ∩ E).card ≤ E.card := card_le_card inter_subset_right
  omega

end TernaryAt

assert_kernel_only TernaryAt.routed_read
assert_kernel_only TernaryAt.routed_limit
#print axioms Zakharov.Lattice.TernaryAt.routed_limit
end Zakharov.Lattice
