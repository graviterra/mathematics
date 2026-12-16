import TetraStereo.Combinatorics.UniversalRecoverSparseMany

/-! # The sparse one-error obstruction from degree-two rows and leaf columns -/
namespace TetraStereo.Combinatorics.Universal.Recover.Sparse
open Finset

variable {m p q d : ℕ} {L : Fin m → Fin p} {R : Fin m → Fin q}

variable {L₅ : Fin m → Fin 5} {R₇ : Fin m → Fin 7}

def low (L : Fin m → Fin p) := univ.filter fun i => deg L i ≤ 2
def high (R : Fin m → Fin q) := univ.filter fun j => 3 ≤ deg R j
def leaves (R : Fin m → Fin q) := univ.filter fun j => deg R j = 1

theorem low_iff {i} : i ∈ low L ↔ deg L i ≤ 2 := by simp [low]
theorem high_iff {i} : i ∈ high L ↔ 3 ≤ deg L i := by simp [high]
theorem leaves_iff {i} : i ∈ leaves L ↔ deg L i = 1 := by simp [leaves]

theorem high_cost (h : ∀ j, 1 ≤ deg R j) :
    6*q + (edges R (high R)).card ≤ 3*m + 3*(edges R (leaves R)).card := by
  have f (i : Fin q) :
      6 + (if i ∈ high R then deg R i else 0) ≤
      3*deg R i + 3*(if i ∈ leaves R then deg R i else 0) := by
    have a := h i
    simp only [high_iff,leaves_iff]
    split <;> split <;> omega
  have b := sum_le_sum (s := univ) fun i _ => f i
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,total,← sum_filter] at b
  have eq (A : Finset (Fin q)) : (univ.filter fun i => i ∈ A) = A := by ext; simp
  rw [eq,eq,degree_sum,degree_sum,Nat.mul_comm q] at b
  exact b

private theorem leaf_set (R : Fin m → Fin q) (s : Finset (Fin m))
    (ne : high R |>.Nonempty) :
    ∃ B : Finset (Fin q), B ≠ univ ∧ edges R B = s ∩ edges R (leaves R) := by
  let X := s ∩ edges R (leaves R)
  refine ⟨X.image R,?_,?_⟩
  · obtain ⟨j,a⟩ := ne
    intro e
    have jmem : j ∈ X.image R := e.symm ▸ mem_univ j
    obtain ⟨x,hx,rfl⟩ := mem_image.mp jmem
    have c := leaves_iff.mp (mem_edges.mp (mem_inter.mp hx).2)
    have b := high_iff.mp a
    omega
  ext x
  rw [mem_edges]
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    have c := leaves_iff.mp (mem_edges.mp (mem_inter.mp hy).2)
    have unique : (fiber R (R y)).card ≤ 1 := c.le
    have xy := card_le_one.mp unique y (mem_fiber.mpr rfl) x (mem_fiber.mpr e.symm)
    exact xy ▸ hy
  exact fun hx => mem_image_of_mem R hx

/-- Mark one left vertex and the leaves incident to it. If any such leaves
exist, at least three further edges must survive after deleting them. -/
theorem leaf_cost (h : Separates 3 L R) (hp : 1 < p) (ne : (high R).Nonempty)
    (lo : ∀ i, 2 ≤ deg L i) :
    3*p + (edges R (leaves R)).card ≤ m + (low L).card := by
  let s := edges R (leaves R)
  have a (i : Fin p) : 3 + (fiber L i ∩ s).card ≤
      deg L i + (if i ∈ low L then 1 else 0) := by
    obtain ⟨B,b,e⟩ := leaf_set R (fiber L i) ne
    by_cases empty : B = ∅
    · subst B
      have z : (fiber L i ∩ s).card = 0 := by rw [show s = edges R (leaves R) from rfl,← e]; simp [edges]
      have d := lo i
      simp only [low_iff]
      split <;> omega
    have w := h.cut (proper_single hp i) (show Proper B from ⟨nonempty_iff_ne_empty.mpr empty,b⟩)
    have j : edges L {i} = fiber L i := by ext; simp [mem_edges,mem_fiber]
    rw [j,e,← inter_assoc,inter_self] at w
    change 3 + 2*(fiber L i ∩ s).card ≤ deg L i + (fiber L i ∩ s).card at w
    omega
  have u := sum_le_sum (s := univ) fun i _ => a i
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_id,total,block_sum,← sum_filter,mul_one] at u
  have e : (univ.filter fun i => i ∈ low L) = low L := by ext; simp
  rwa [e,Nat.mul_comm p] at u

theorem lower_15 (h : Separates 3 L₅ R₇) : 15 ≤ m := by
  by_contra! cheap
  obtain ⟨i,hi⟩ := exists_light L₅ (s := 3) (by omega)
  obtain ⟨j,hj⟩ := exists_light R₇ (s := 3) (by omega)
  have base (x : Fin 5) (y : Fin 7) : 3 ≤ deg L₅ x + deg R₇ y := by
    have := h.pair (by decide) (by decide) x y
    omega
  have lon (x : Fin 5) : 1 ≤ deg L₅ x := by have := base x j; omega
  have ron (y : Fin 7) : 1 ≤ deg R₇ y := by have := base i y; omega
  have adj (x : Fin m) := h.incident (by decide) (by decide) x
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (fiber L₅ i).card from lon i)
  have highx : 3 ≤ deg R₇ (R₇ x) := by
    have a := adj x
    rw [mem_fiber.mp hx] at a
    omega
  have lo (z : Fin 5) : 2 ≤ deg L₅ z := by
    by_contra! err
    have every (y : Fin 7) (_ : y ∈ univ) : 2 ≤ deg R₇ y := by have := base z y; omega
    have f := sum_lt_sum every ⟨R₇ x,mem_univ _,highx⟩
    rw [total] at f
    simp at f
    omega
  have highR : Proper (high R₇) := by
    refine ⟨⟨_,high_iff.mpr highx⟩,fun e => ?_⟩
    have := high_iff.mp (show j ∈ high R₇ from e.symm ▸ mem_univ j)
    omega
  have lowL : Proper (low L₅) := by
    refine ⟨⟨_,low_iff.mpr (show deg L₅ i ≤ 2 by omega)⟩,fun e => ?_⟩
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (fiber R₇ j).card from ron j)
    have t := adj y
    rw [mem_fiber.mp hy] at t
    have := low_iff.mp (show L₅ y ∈ low L₅ from e.symm ▸ mem_univ _)
    omega
  have sub : edges L₅ (low L₅) ⊆ edges R₇ (high R₇) := by
    intro t ht
    have := low_iff.mp (mem_edges.mp ht)
    apply mem_edges.mpr
    apply high_iff.mpr
    have := adj t
    omega
  have c := h.cut lowL highR
  rw [inter_eq_left.mpr sub] at c
  have z := high_cost ron
  have a := leaf_cost h (by decide) highR.1 lo
  have b : (edges L₅ (low L₅)).card = (low L₅).card*2 := by
    rw [← degree_sum]
    apply sum_const_nat
    intro t ht
    exact (low_iff.mp ht).antisymm (lo t)
  have sz := (low L₅).card_le_univ
  rw [Fintype.card_fin] at sz
  omega

assert_kernel_only high_cost
assert_kernel_only leaf_cost
assert_kernel_only lower_15
end TetraStereo.Combinatorics.Universal.Recover.Sparse
