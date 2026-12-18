import TetraStereo.Combinatorics.GeoMidSlice

/-!
# A tall fiber gives a half-integral hollow section

Center the horizontal coordinates at the common fiber. Average a
candidate positive distribution with a second distribution on the
two endpoints. Its mean height sweeps a closed interval of length at
least one, so one choice has integral mean in all three coordinates.
-/
namespace Zakharov.Slice
open Family Finset
variable {n : ℕ} {b : Fin 3 → Row (Fin n)}

private theorem sweep (s a d : ℝ) (gap : a + 2 ≤ d) :
    ∃ (t : ℝ) (k : ℤ), 0 ≤ t ∧ t ≤ 1 ∧ s + (1-t)*a + t*d = 2*(k:ℝ) := by
  let k := ⌈(s+a)/2⌉
  have lo : (s+a)/2 ≤ (k:ℝ) := Int.le_ceil _
  have hi : (k:ℝ) < (s+a)/2 + 1 := Int.ceil_lt_add_one _
  have pos : 0 < d-a := by linarith
  let t := (2*(k:ℝ)-s-a)/(d-a)
  refine ⟨t,k,div_nonneg (by linarith) pos.le,(div_le_iff₀ pos).mpr (by linarith),?_⟩
  have eq : t*(d-a) = 2*(k:ℝ)-s-a := div_mul_cancel₀ _ pos.ne'
  linear_combination eq

theorem tall_centered (h : HollowImage b) {o t : Fin n}
    (x : b 0 t = b 0 o) (y : b 1 t = b 1 o) (tall : b 2 o + 2 ≤ b 2 t) :
    HalfHollow ![fun i => b 0 i - b 0 o,fun i => b 1 i - b 1 o] := by
  intro θ pos total s hs
  obtain ⟨a,k,lo,hi,eq⟩ := sweep (∑ i, θ i * (b 2 i : ℝ)) (b 2 o) (b 2 t)
    (by exact_mod_cast tall)
  let μ (i) := (θ i + (if i = o then 1-a else 0) + (if i = t then a else 0)) / 2
  have hp (i) : 0 < μ i := by
    unfold μ
    have := pos i
    split_ifs <;> linarith
  have avg (v : Fin n → ℝ) :
      2 * ∑ i, μ i * v i = (∑ i, θ i * v i) + (1-a)*v o + a*v t := by
    rw [mul_sum]
    simp only [show ∀ i, 2 * (μ i * v i) =
      θ i * v i + (if i = o then 1-a else 0)*v i + (if i = t then a else 0)*v i from
        fun i => by unfold μ; ring,sum_add_distrib,ite_mul,zero_mul]
    simp
  have hm : ∑ i, μ i = 1 := by
    have ht := avg (fun _ => 1)
    simp only [mul_one,total] at ht
    linarith
  have hor (v : Row (Fin n)) (r : ℤ) (e : v t = v o)
      (hv : ∑ i, θ i * ((v i - v o : ℤ) : ℝ) = 2*(r:ℝ)) :
      ∑ i, μ i * (v i : ℝ) = ((r + v o : ℤ):ℝ) := by
    have he := avg (fun i => (v i : ℝ))
    rw [e] at he
    simp only [Int.cast_sub,mul_sub,sum_sub_distrib,← sum_mul,total] at hv
    rw [Int.cast_add]
    linear_combination he / 2 + hv / 2
  apply h μ hp hm ![s 0+b 0 o,s 1+b 1 o,k]
  intro l
  fin_cases l
  · exact hor _ _ x (hs 0)
  · exact hor _ _ y (hs 1)
  · exact mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
      ((avg (fun i => (b 2 i : ℝ))).trans eq)

theorem tall_hollow (h : HollowImage b) {o t : Fin n}
    (xo : b 0 o = 0) (yo : b 1 o = 0) (xt : b 0 t = 0) (yt : b 1 t = 0)
    (tall : b 2 o + 2 ≤ b 2 t) : HalfHollow ![b 0,b 1] := by
  simpa only [xo,yo,sub_zero] using
    tall_centered h (xt.trans xo.symm) (yt.trans yo.symm) tall

assert_kernel_only tall_centered
assert_kernel_only tall_hollow
end Zakharov.Slice
