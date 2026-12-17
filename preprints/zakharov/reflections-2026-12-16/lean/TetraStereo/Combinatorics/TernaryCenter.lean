import TetraStereo.Combinatorics.PairMidpoint

/-! # A ternary relation through one private point forces reflection -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n : ℕ} {b : Fin 5 → Row (Fin n)} {F A B Q : Finset (Fin n)}
  {x y q z : Fin 5 → ℤ}

theorem triple_rep (hq : Represents b Q q) (ha : Represents b A x) (hb : Represents b B y)
    (eq : ∀ l, q l + x l + y l = 3 * z l) : Represents b (Q ∪ A ∪ B) z := by
  obtain ⟨u,nu,mu,su,uq⟩ := hq
  obtain ⟨v,nv,mv,sv,vx⟩ := ha
  obtain ⟨w,nw,mw,sw,wy⟩ := hb
  refine ⟨fun i => (u i + v i + w i) / 3, fun i => ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (add_nonneg (add_nonneg (nu i) (nv i)) (nw i)) (by norm_num)
  · intro i
    rw [mem_union,mem_union,mu,mv,mw]
    have := nu i
    have := nv i
    have := nw i
    constructor
    · rintro ((h|h)|h) <;> linarith
    · intro h
      by_contra! he
      linarith [he.1.1,he.1.2,he.2]
  · rw [←sum_div,sum_add_distrib,sum_add_distrib,su,sv,sw]
    norm_num
  · intro l
    have e : (q l : ℝ) + x l + y l = 3 * (z l : ℝ) := by exact_mod_cast eq l
    simp_rw [div_mul_eq_mul_div,add_mul]
    rw [←sum_div,sum_add_distrib,sum_add_distrib,uq,vx,wy,e]
    ring

def turn3 (q : Fin 5 → ℤ) (r : Space 3 5) : Space 3 5 :=
  fun l => -(q l : ZMod 3) - r l

theorem turn3_twice (q : Fin 5 → ℤ) : Function.Involutive (turn3 q) := by
  intro r
  funext l
  simp [turn3]

theorem ternary_reflection (hq : Site b F q) (one : ∀ z, Site b F z → z = q)
    (ha : Represents b A x) (hb : Represents b B y)
    (he : turn3 q (point 3 x) = point 3 y) :
    A ⊆ F ∧ B ⊆ F ∧ ∀ l, x l + y l = 2 * q l := by
  let z (l : Fin 5) := (q l + x l + y l) / 3
  have eq (l) : q l + x l + y l = 3 * z l := by
    have cast : ((q l + x l + y l : ℤ) : ZMod 3) = 0 := by
      simp only [Int.cast_add]
      have h : -(q l : ZMod 3) - x l = y l := congrFun he l
      rw [←h]
      ring
    have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp cast
    exact (Int.mul_ediv_cancel' d).symm
  obtain ⟨Q,hQ,large,only⟩ := hq.private_support
  have rep := triple_rep hQ ha hb eq
  have sub : Q ⊆ Q ∪ A ∪ B := subset_union_left.trans subset_union_left
  have st : Site b F z := ⟨hq.peak,_,rep,lt_of_lt_of_le large (card_le_card sub),
    fun T ht h => only T ht (sub.trans h)⟩
  have hz := one z st
  have inc := (union_subset_iff.mp (transfer_rep hq.peak hQ (hz ▸ rep : Represents b (Q ∪ A ∪ B) q)
    (by obtain ⟨T,hT,i⟩ := (show Viable b Q from ⟨q,hQ⟩).extend
        rwa [← only T (mem_peaks.mp hT) i])))
  exact ⟨(union_subset_iff.mp inc.1).2,inc.2,fun l => by have := eq l; rw [hz] at this; omega⟩

assert_kernel_only triple_rep
assert_kernel_only turn3_twice
assert_kernel_only ternary_reflection
#print axioms Zakharov.Lattice.ternary_reflection
end Zakharov.Lattice
