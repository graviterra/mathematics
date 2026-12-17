import TetraStereo.Combinatorics.GeoSliceReduction

/-! # Composition of moves acting on doubled lattice slices -/

namespace Zakharov.Slice.Move
open Finset Ten

variable (M N : Move)

/-- Apply `M` followed by `N`. -/
def stack : Move where
  a i j := ∑ k, N.a i k * M.a k j
  t := N.apply M.t
  v i j := ∑ k, M.v i k * N.v k j

private theorem multiply {a b c d : Fin 3 → Point}
    (h : ∀ i j, (∑ k, b i k * c k j) = if i = j then 1 else 0)
    (g : ∀ i j, (∑ k, a i k * d k j) = if i = j then 1 else 0)
    (i j : Fin 3) :
    (∑ k, (∑ l, a i l * b l k) * (∑ m, c k m * d m j)) = if i = j then 1 else 0 := by
  have H (l) : (∑ k, b l k * ∑ u, c k u * d u j) = d l j := by
    simp only [mul_sum,← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul,h]
    simp
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,H]
  exact g i j

theorem stack_ok (okM : M.ok) (okN : N.ok) : (M.stack N).ok = true := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at okM okN ⊢
  exact ⟨multiply okM.1 okN.1, multiply okN.2 okM.2⟩

theorem stack_apply (p : Point) (j : Fin 3) :
    (M.stack N).apply p j = N.apply (M.apply p) j :=
  (M.compose (N.t j) (N.a j) p).symm

theorem stack_fix (fixM : ∀ q, M.apply q 2 = q 2) (fixN : ∀ q, N.apply q 2 = q 2)
    (q : Point) : (M.stack N).apply q 2 = q 2 := by
  rw [stack_apply,fixN,fixM]

theorem stack_twice (fixM : ∀ q, M.apply q 2 = q 2) (x y : ℤ) (j : Fin 3) :
    (M.stack N).twice x y j = N.twice (M.twice x y 0) (M.twice x y 1) j := by
  have h0 : M.t 2 = 0 := by simpa [apply] using fixM 0
  have eq : ![M.twice x y 0,M.twice x y 1,2] = M.apply ![x,y,2] + M.t := by
    funext k
    fin_cases k
    · rfl
    · rfl
    · simp [fixM,h0]
  rw [twice,stack_apply,twice,eq]
  change N.apply _ j + N.apply M.t j = _
  simp only [apply,Pi.add_apply,mul_add,sum_add_distrib]
  ring

assert_kernel_only stack_ok
assert_kernel_only stack_fix
assert_kernel_only stack_twice
end Zakharov.Slice.Move
