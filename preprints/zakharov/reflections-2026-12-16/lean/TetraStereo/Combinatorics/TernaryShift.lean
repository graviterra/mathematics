import TetraStereo.Combinatorics.TernaryResult

/-! # Saturated faces exclude every collision with a matching binary color -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B Q : Finset (Fin n)}
  {x y q z : Fin 5 → ℤ}
  {P : Finset (Space 3 5)} {r : Space 3 5}

theorem ternary_move (ha : Represents b A x) (hb : Represents b B y)
    (e : point 3 x = point 3 y) :
    ∃ z, Represents b (A ∪ B) z ∧ parity z = parity x := by
  let d (l : Fin 5) := (y l - x l) / 3
  let z (l : Fin 5) := x l + 2 * d l
  have eq (l) : y l - x l = 3 * d l := by
    have cast : ((y l - x l : ℤ) : ZMod 3) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]
      exact (congrFun e l).symm
    exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp cast)).symm
  refine ⟨z,?_,?_⟩
  · have he (l) : x l + y l + y l = 3 * z l := by
      have := eq l
      unfold z
      omega
    simpa only [union_assoc,union_idempotent] using triple_rep ha hb hb he
  · funext l
    apply Fin.ext
    simp only [parity,z]
    omega

namespace TernaryAt
variable {ticket : Fin n → Space 3 5} {read : Space 3 5 → Fin 5 → ℤ}
  (h : TernaryAt b F q P ticket read)
include h

theorem at_center (ha : Represents b A x) (eq : point 3 x = point 3 q) : x = q := by
  obtain ⟨D,hD,_⟩ := h.site.private_support
  have sx := (ternary_reflection h.site h.one ha hD (by rw [eq,turn3_self])).2.2
  exact funext fun l => by have := sx l; omega

theorem face_isolated (cap : F.card ≤ 32) (big : 138 ≤ P.card)
    (ha : Represents b A x) (af : A ⊆ F)
    (eq : point 3 x = r) (hr : r ∈ P) (ex : read r = x)
    (hb : Represents b B y) (ey : point 3 y = r) : y = x := by
  by_cases ne : r = point 3 q
  · exact (h.at_center hb (ey.trans ne)).trans (h.at_center ha (eq.trans ne)).symm
  have t : r ∈ forced3 q P := by
    rw [(h.saturates cap big).2.2]
    exact h.budget r hr ne A (by rwa [ex]) af
  exact (forced3_isolated h.site h.one read h.ok t hb ey).2.trans ex

theorem color_read (big : 138 ≤ P.card) (cap : F.card ≤ 32)
    (ha : Represents b A x) (hb : Represents b B y)
    (matchColor : parity x = parity y)
    (cover : ∀ G, Peak b G → B ⊆ G → G.card ≤ 32 ∧ ∃ z, TernaryAt b G z P ticket read) :
    read (point 3 x) = x := by
  have hr := h.full cap big ha
  obtain ⟨eq,D,hD⟩ := h.ok _ hr
  obtain ⟨u,rep,par⟩ := ternary_move ha hD eq.symm
  have v := rep.midpoint hb (par.trans matchColor)
  obtain ⟨G,hG,sub⟩ := v.extend
  obtain ⟨ad,bg⟩ := union_subset_iff.mp sub
  obtain ⟨cg,z,hz⟩ := cover G (mem_peaks.mp hG) bg
  exact (hz.face_isolated cg big hD (union_subset_iff.mp ad).2 eq hr rfl ha rfl).symm

end TernaryAt

assert_kernel_only ternary_move
assert_kernel_only TernaryAt.at_center
assert_kernel_only TernaryAt.face_isolated
assert_kernel_only TernaryAt.color_read
#print axioms Zakharov.Lattice.TernaryAt.color_read
end Zakharov.Lattice
