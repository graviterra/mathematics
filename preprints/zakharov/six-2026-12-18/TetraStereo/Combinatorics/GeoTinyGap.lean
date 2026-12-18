import TetraStereo.Combinatorics.GeoTinyGapMix

/-!
# A uniform bound on the spread of vertical interpolation errors

The anchor-plane term is identical in all the interpolating
distributions. Subtracting two heights removes it entirely.
-/
namespace Zakharov.Slice
open Family Finset
variable {m : ℕ} {b : Fin 3 → Row (Fin m)} {o i j : Fin m} {u v : ℤ}

theorem tiny_pair (ho : HollowImage b) (h : InteriorTriangle b o i j u v)
    (k l : Fin m) :
    |residual b o i j k - residual b o i j l| ≤ 7 * minor b o i j := by
  have strong : ∀ t, ∃ μ : Fin m → ℝ, Column b u v μ ∧ 1/216 ≤ μ t := by
    intro t
    obtain ⟨μ,col,big⟩ := tiny_strong h t
    exact ⟨μ,col,le_trans (by norm_num) big⟩
  obtain ⟨θ,pos,center⟩ := positive_column strong (Nat.zero_lt_of_lt o.isLt)
  obtain ⟨A,mix⟩ := interpolation h
  obtain ⟨μ,left,_,eμ⟩ := mix k
  obtain ⟨ν,right,_,eν⟩ := mix l
  obtain ⟨a,d,c,ha,hd,hc,mass,_⟩ := h
  have gap := column_gap ho pos center left right
  let N := ((7 * minor b o i j : ℤ) : ℝ)
  have hn : 0 ≤ N := by unfold N; exact_mod_cast (show 0 ≤ 7 * minor b o i j by omega)
  have eq : ((residual b o i j k - residual b o i j l : ℤ) : ℝ) =
      N * ((∑ t, μ t * (b 2 t : ℝ)) - ∑ t, ν t * (b 2 t : ℝ)) := by
    unfold N
    rw [mul_sub,eμ,eν]
    push_cast
    ring
  have le := mul_le_mul_of_nonneg_left gap hn
  rw [mul_one] at le
  have bound : |((residual b o i j k - residual b o i j l : ℤ) : ℝ)| ≤ N := by
    rw [eq,abs_mul,abs_of_nonneg hn]
    exact le
  unfold N at bound
  exact_mod_cast bound

theorem tiny_gap (ho : HollowImage b) (h : InteriorTriangle b o i j u v)
    (k : Fin m) :
    |minor b o i j * delta b o k 2 - minor b o k j * delta b o i 2 -
      minor b o i k * delta b o j 2| ≤ 7 * minor b o i j := by
  have hz : residual b o i j o = 0 := by simp [residual,minor,delta]
  have pair := tiny_pair ho h k o
  rw [hz,sub_zero] at pair
  exact pair

assert_kernel_only tiny_pair
assert_kernel_only tiny_gap
end Zakharov.Slice
