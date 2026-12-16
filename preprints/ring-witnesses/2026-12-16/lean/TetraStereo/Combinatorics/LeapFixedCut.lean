import TetraStereo.Combinatorics.LeapFixedTight

/-!
# The complementary cut for distances two, four and five

If the two selected degrees sum to at most d+1 there can be no edge
between the selected classes. Cutting one class against the complement
of the other leaves at least d edges outside both classes.
-/

namespace TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed

open Finset Sparse

variable {m p q d r s : ℕ} {L : Fin m → Fin p} {R : Fin m → Fin q}

theorem reserve (h : Separates d L R) (hp : 1 < p) (hq : 1 < q)
    {A : Finset (Fin p)} {B : Finset (Fin q)} (ha : Proper A) (hb : Proper B)
    {a b : ℕ} (left : ∀ i ∈ A, deg L i = a) (right : ∀ j ∈ B, deg R j = b)
    (small : a + b ≤ d+1) : d + A.card*a + B.card*b ≤ m := by
  have proper : Proper Bᶜ := by
    refine ⟨nonempty_iff_ne_empty.mpr ?_,?_⟩
    · simpa using hb.2
    · simpa using hb.1.ne_empty
  have sub : edges L A ⊆ edges R Bᶜ := by
    intro x hx
    apply mem_edges.mpr
    apply mem_compl.mpr
    intro yes
    have e := h.incident hp hq x
    rw [left _ (mem_edges.mp hx),right _ yes] at e
    omega
  have c := h.cut ha proper
  rw [inter_eq_left.mpr sub] at c
  have eq : edges R Bᶜ = (edges R B)ᶜ := by ext; simp [mem_edges]
  rw [eq,card_compl,Fintype.card_fin] at c
  have ca : (edges L A).card = A.card*a := by rw [← degree_sum]; exact sum_const_nat left
  have cb : (edges R B).card = B.card*b := by rw [← degree_sum]; exact sum_const_nat right
  have size := (edges R B).card_le_univ
  rw [Fintype.card_fin] at size
  omega

def blocks (d m i j r s : ℕ) :=
  let a := floorDeg m d 7 j
  let b := floorDeg m d 5 i
  let x := keep 5 i m a r
  let y := keep 7 j m b s
  a r + b s ≤ d+1 ∧ 0 < x ∧ 0 < y ∧ m < d + x * a r + y * b s

instance (d m i j r s : ℕ) : Decidable (blocks d m i j r s) := by
  unfold blocks
  infer_instance

variable {A : Fin m → Fin 5} {B : Fin m → Fin 7}

theorem no_block (h : Separates d A B) (hr : r ≤ 1) (hs : s ≤ 1) :
    ¬ blocks d m (odds A) (odds B) r s := by
  rintro ⟨small,x,y,big⟩
  obtain ⟨U,hu,cu,left⟩ := choose_tight h (by decide) (Or.inr rfl) hr x
  obtain ⟨V,hv,cv,right⟩ := choose_tight h.symm (by decide) (Or.inl rfl) hs y
  have b := reserve h (by decide) (by decide) hu hv left right small
  rw [cu,cv] at b
  exact big.not_ge b

set_option maxRecDepth 4096 in
theorem exceptional_check :
    ∀ d ∈ ([2,4,5] : List ℕ), ∀ i ∈ List.range 6, ∀ j ∈ List.range 8,
      let m := cost d - 1
      i%2 = m%2 → j%2 = m%2 → feasible d m i j →
        blocks d m i j 0 0 ∨ blocks d m i j 0 1 ∨
        blocks d m i j 1 0 ∨ blocks d m i j 1 1 := by
  decide +kernel

theorem exceptional_bound (hd : d ∈ ([2,4,5] : List ℕ)) (h : Separates d A B) :
    cost d ≤ m := by
  by_contra! cheap
  obtain ⟨U,V,sep⟩ := pad h (show m ≤ cost d - 1 by omega)
  obtain ⟨il,ip⟩ := odd_count U
  obtain ⟨jl,jp⟩ := odd_count V
  have z := exceptional_check d hd (odds U) (List.mem_range.mpr (by omega))
    (odds V) (List.mem_range.mpr (by omega)) ip jp (necessary sep)
  rcases z with z|z|z|z <;> exact no_block sep (by decide) (by decide) z

assert_kernel_only reserve
assert_kernel_only no_block
assert_kernel_only exceptional_check
assert_kernel_only exceptional_bound

end TetraStereo.Combinatorics.Universal.Recover.Reading.Fixed
