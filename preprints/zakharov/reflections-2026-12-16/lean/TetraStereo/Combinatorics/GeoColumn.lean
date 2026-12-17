import TetraStereo.Combinatorics.GeoTallMove

/-!
# Height bands above interior lattice points

Fix an integral planar barycentre and a strictly positive distribution
above it. Its height determines two consecutive integer walls. Any other
distribution over that barycentre must stay in the closed band, since
crossing either wall would give a strictly positive distribution with
all three coordinates integral.
-/
namespace Zakharov.Slice
open Family Finset
variable {n : ℕ} {b : Fin 3 → Row (Fin n)}
  {u v : ℤ} {θ μ ν : Fin n → ℝ}

def Column (b : Fin 3 → Row (Fin n)) (u v : ℤ) (θ : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ θ i) ∧ (∑ i, θ i) = 1 ∧
  (∑ i, θ i * (b 0 i : ℝ)) = u ∧ (∑ i, θ i * (b 1 i : ℝ)) = v

theorem column_sum_div (s : Fin n → ℝ) (d : ℝ) :
    ∑ i, s i / d = (∑ i, s i) / d := by
  simp only [div_eq_mul_inv,←sum_mul]

private theorem column_block (h : HollowImage b) (pos : ∀ i, 0 < θ i)
    (center : Column b u v θ) (other : Column b u v μ)
    (k : ℤ) (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t)
    (wall : s * (∑ i, θ i * (b 2 i : ℝ)) + t * (∑ i, μ i * (b 2 i : ℝ)) =
      (s+t) * (k:ℝ)) : False := by
  have sumpos := add_pos_of_pos_of_nonneg hs ht
  let α := fun i => (s*θ i + t*μ i) / (s+t)
  have positive (i) : 0 < α i :=
    div_pos (add_pos_of_pos_of_nonneg (mul_pos hs (pos i)) (mul_nonneg ht (other.1 i))) sumpos
  have total : ∑ i, α i = 1 := by
    simp only [α,column_sum_div,sum_add_distrib,←mul_sum,center.2.1,other.2.1,mul_one,
      div_self sumpos.ne']
  have atRow (x : Row (Fin n)) (a : ℤ)
      (eq : s * (∑ i, θ i * (x i : ℝ)) + t * (∑ i, μ i * (x i : ℝ)) = (s+t)*(a:ℝ)) :
      ∑ i, α i * (x i : ℝ) = a := by
    simp only [α,div_mul_eq_mul_div,column_sum_div,add_mul,sum_add_distrib,mul_assoc,
      ←mul_sum]
    rw [eq,mul_div_cancel_left₀ _ sumpos.ne']
  refine h α positive total ![u,v,k] ?_
  intro l
  fin_cases l
  · exact atRow (b 0) u (by rw [center.2.2.1,other.2.2.1,add_mul])
  · exact atRow (b 1) v (by rw [center.2.2.2,other.2.2.2,add_mul])
  · exact atRow _ k wall

theorem column_band (h : HollowImage b) (pos : ∀ i, 0 < θ i)
    (center : Column b u v θ) :
    ∃ k : ℤ, ∀ μ, Column b u v μ →
      (k:ℝ) ≤ (∑ i, μ i * (b 2 i : ℝ)) ∧ (∑ i, μ i * (b 2 i : ℝ)) ≤ (k:ℝ)+1 := by
  let z := ∑ i, θ i * (b 2 i : ℝ)
  let k := ⌊z⌋
  have lo : (k:ℝ) ≤ z := Int.floor_le _
  have hi : z < (k:ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨k,fun μ other => ?_⟩
  let w := ∑ i, μ i * (b 2 i : ℝ)
  change (k:ℝ) ≤ w ∧ w ≤ (k:ℝ)+1
  constructor
  · by_contra! out
    refine column_block h pos center other k ((k:ℝ)-w) (z-k)
      (sub_pos.mpr out) (sub_nonneg.mpr lo) ?_
    unfold z w
    ring
  · by_contra! out
    refine column_block h pos center other (k+1) (w-((k:ℝ)+1)) ((k:ℝ)+1-z)
      (sub_pos.mpr out) (sub_nonneg.mpr hi.le) ?_
    unfold z w
    push_cast
    ring

theorem column_gap (h : HollowImage b) (pos : ∀ i, 0 < θ i)
    (center : Column b u v θ) (left : Column b u v μ) (right : Column b u v ν) :
    |(∑ i, μ i * (b 2 i : ℝ)) - ∑ i, ν i * (b 2 i : ℝ)| ≤ 1 := by
  obtain ⟨k,hk⟩ := column_band h pos center
  obtain ⟨lo,hi⟩ := hk μ left
  obtain ⟨lo',hi'⟩ := hk ν right
  rw [abs_le]
  constructor <;> linarith

assert_kernel_only column_band
assert_kernel_only column_gap
end Zakharov.Slice
