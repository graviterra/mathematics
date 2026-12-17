import TetraStereo.Combinatorics.ThreeResult

/-! # A nontrivial relation using some extra point -/
namespace Zakharov.Lattice
open Finset Family EmptySimplexPacking EmptySimplex.Contraction
open scoped Classical
variable {n p : ℕ} {b : Fin 5 → Row (Fin n)} {F G H : Finset (Fin n)}
  {q r s : Fin 5 → ℤ}
variable [Fact p.Prime]

theorem three_collision (v : Fin n ⊕ Fin 3 → Space p 5) (hn : 124 ≤ n) :
    ∃ w : Fin n ⊕ Fin 3 → ZMod p, Kills v w 5 ∧ w ≠ 0 := by
  let F (w : Fin n ⊕ Fin 3 → ZMod p) (l : Tests 5) := ∑ i, w i * evalTest l (v i)
  have hninj : ¬Function.Injective F := by
    intro inj
    have le := Fintype.card_le_of_injective _ inj
    simp only [Fintype.card_fun,ZMod.card,Fintype.card_sum,Fintype.card_fin] at le
    have l := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp le
    have ct : Fintype.card (Tests 5) = 126 := by
      unfold Tests
      rw [Sym.card_sym_eq_choose,Fintype.card_option,Fintype.card_fin]
      decide
    omega
  unfold Function.Injective at hninj
  push_neg at hninj
  obtain ⟨u,w,eq,ne⟩ := hninj
  refine ⟨u-w,?_,sub_ne_zero.mpr ne⟩
  intro l hl
  have he := congrFun eq (padded l (show l.length < 5 by omega))
  simp only [F,eval_padded] at he
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,he,sub_self]

theorem three_depend {v : Fin n → Space p 5} (hv : Hollow p v)
    (z : Fin 3 → Fin 5 → ℤ) (hn : 124 ≤ n) :
    ∃ w : Fin n ⊕ Fin 3 → ZMod p, Kills (marked v z) w 5 ∧ ∃ i, w (.inr i) ≠ 0 := by
  obtain ⟨w,hw,ne⟩ := three_collision (marked v z) hn
  refine ⟨w,hw,?_⟩
  by_contra! no
  have old : Kills v (fun i => w (.inl i)) 5 := by
    intro l hl
    simpa [Fintype.sum_sum_type,marked,no] using hw l hl
  have van : (fun i => w (Sum.inl i)) = 0 := by
    by_contra nz
    have := MomentFive.relation_bound hv old nz
    omega
  apply ne
  funext i
  cases i with
  | inl a => exact congrFun van a
  | inr j => exact no j

assert_kernel_only three_collision
assert_kernel_only three_depend
end Zakharov.Lattice
