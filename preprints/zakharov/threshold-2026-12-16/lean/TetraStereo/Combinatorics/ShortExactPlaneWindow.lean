import TetraStereo.Combinatorics.ShortExactEighteen

/-! # The unique possible size of a triangular obstruction -/
namespace Zakharov.Transport.Trio
open Family.Plane Finset Last Specialize.Triple
variable {m p q : ℕ} {B : Configuration (Fin m) 2}

def block (B : Configuration (Fin m) 2) (k : Fin 3) (u : ℤ) :=
  (side B k).filter fun i => along B k i = u

theorem split_side (h : PlaneCaps B) (k : Fin 3) :
    (side B k).card ≤ L 4 ∧ (block B k 1).card ≤ 9 ∧
    2*m ≤ (side B k).card + (block B k 1).card + 2*L 4 + 18 ∧
    1 ≤ (block B k 0).card ∧ 1 ≤ (block B k 2).card ∧
    (block B k 0).card + (block B k 2).card + (block B k 1).card = (side B k).card ∧
    (∀ j, j ≠ k → 2*m ≤ (side B k).card + (block B k 1).card + (side B j).card + L 4 + 18) ∧
    ((block B k 1).card ≤ 8 → (side B k).card ≤ 18 → 42 < m → 2*L 4 < m →
      (block B k 0).card = 5 ∧ (block B k 2).card = 5) := by
  let x i := B i 0
  let y i := B i 1
  obtain ⟨tri,cap,cx,cy,cz⟩ := h
  change Triangle x y at tri
  change ∀ a b, pop x y a b ≤ 9 at cap
  have c₀ : (side B 0).card = pop x y 0 0 + pop x y 0 2 + pop x y 0 1 :=
    (side_total (I:=fun i => x i = 0) (fun i => by have := tri.1 i; omega) (by decide)).symm
  have c₁ : (side B 1).card = pop x y 0 0 + pop x y 2 0 + pop x y 1 0 :=
    (side_total (I:=fun i => y i = 0) (fun i => by have := tri.1 i; omega) (by decide)).symm
  have eu : side B 2 = univ.filter (fun i => x i + y i = 2) := by
    ext i
    change i ∈ (univ.filter fun j => 2 - x j - y j = 0) ↔ _
    simp only [mem_filter,mem_univ,true_and]
    omega
  have c₂ : (side B 2).card = pop x y 0 2 + pop x y 2 0 + pop x y 1 1 := by
    rw [eu]
    exact (side_total (fun i => by have := tri.1 i; omega) (by decide)).symm
  have l₀ : (side B 0).card ≤ L 4 := cx
  have l₁ : (side B 1).card ≤ L 4 := cy
  have l₂ : (side B 2).card ≤ L 4 := eu ▸ cz
  have b₀ (u) : (block B 0 u).card = pop x y 0 u := by
    simp [block,side,levels,along,filter_filter,pop,x,y]
  have b₁ (u) : (block B 1 u).card = pop x y u 0 := by
    simp [block,side,levels,along,filter_filter,pop,x,y,and_comm]
  have b₂ (u) : (block B 2 u).card = pop x y u (2-u) := by
    unfold block pop
    rw [eu,filter_filter]
    congr 1
    ext i
    have eq : along B 2 i = x i := rfl
    simp only [mem_filter,mem_univ,true_and,eq]
    omega
  have pos (a b) (he : ∃ i, x i = a ∧ y i = b) : 1 ≤ pop x y a b := by
    obtain ⟨i,hi⟩ := he
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have := pos _ _ tri.2.1
  have := pos _ _ tri.2.2.1
  have := pos _ _ tri.2.2.2
  have := cap 0 1
  have := cap 1 0
  have := cap 1 1
  have := tri.total
  have fl (j) : (side B j).card ≤ L 4 := by fin_cases j <;> assumption
  have tot : 2*m = (side B 0).card + (side B 1).card + (side B 2).card +
      pop x y 0 1 + pop x y 1 0 + pop x y 1 1 := by omega
  have high (i j : Fin 3) (hne : j ≠ i) :
      2*m ≤ (side B i).card + (block B i 1).card + (side B j).card + L 4 + 18 := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue,Fin.reduceFinMk,b₀,b₁,b₂,show (2:ℤ)-1 = 1 by decide] at * <;> omega
  refine ⟨fl _,?_,?_,?_,?_,?_,high k,?_⟩ <;>
    fin_cases k <;> simp only [Fin.isValue,Fin.reduceFinMk,b₀,b₁,b₂,
      show (2:ℤ)-1 = 1 by decide, sub_zero,sub_self] <;> omega

assert_kernel_only split_side
end Zakharov.Transport.Trio
