import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefExchangeSix

/-! # Exact odd-frequency pairs and triples with uniformly small relative shifts -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Tuning

open Real Census

variable {h : ℝ}

def Negative (h w : ℝ) : Prop :=
  0 < w ∧ ∀ x p, Spring.position w x p h = -x ∧ Spring.velocity w x p h = -p

theorem odd (hh : 0 < h) (k : ℕ) :
    Negative h (π/h*(2*(k:ℝ)+1)) := by
  refine ⟨by positivity,fun x p => ?_⟩
  have t : π/h*(2*(k:ℝ)+1)*h = ((2*k+1:ℕ):ℝ)*π := by
    push_cast; field_simp
  simp only [Spring.position,Spring.velocity,t,sin_nat_mul_pi,cos_nat_mul_pi]
  simp [pow_add,pow_mul]

/-- The even index is at least four, so the lower frequency is positive. -/
def index (k : ℕ) := 2*((k:ℝ)+2)

theorem pair (hh : 0 < h) (k : ℕ) :
    let s := π/h
    let N := index k
    let w := s*(2*N+1)
    let v := w+2*s
    let D := v^2-w^2
    Negative h w ∧ Negative h v ∧ 0 < D ∧ N*D < 4*w^2 := by
  intro s N w v D
  have hs : 0 < s := by unfold s; positivity
  have hn : 0 < N := by unfold N index; positivity
  refine ⟨?_,?_,?_,?_⟩
  · convert odd hh (2*(k+2)) using 1
    unfold w s N index; push_cast; ring
  · convert odd hh (2*(k+2)+1) using 1
    unfold v w s N index; push_cast; ring
  · rw [show D = 8*s^2*(N+1) by unfold D v w; ring]
    positivity
  · apply sub_pos.mp
    rw [show 4*w^2 - N*D = 4*s^2*(2*N^2+2*N+1) by unfold D v w; ring]
    positivity

theorem triple (hh : 0 < h) (k : ℕ) :
    let s := π/h
    let N := index k
    let w := s*(N^2+1)
    let u := s*(N^2-1-2*N)
    let v := s*(N^2-1+2*N)
    let D := 4*s^2*N*(N^2-1)
    Negative h w ∧ Negative h u ∧ Negative h v ∧
    u^2 = w^2-D ∧ v^2 = w^2+D ∧ 0 < D ∧ N*D < 4*w^2 := by
  intro s N w u v D
  have hs : 0 < s := by unfold s; positivity
  have hn : 4 ≤ N := by unfold N index; linarith [Nat.cast_nonneg (α := ℝ) k]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · convert odd hh (2*k^2+8*k+8) using 1
    unfold w s N index; push_cast; ring
  · convert odd hh (2*k^2+6*k+3) using 1
    unfold u s N index; push_cast; ring
  · convert odd hh (2*k^2+10*k+11) using 1
    unfold v s N index; push_cast; ring
  · unfold u w D; ring
  · unfold v w D; ring
  · have hn' : 0 < N^2-1 := by nlinarith
    unfold D
    exact mul_pos (mul_pos (by positivity) (by linarith)) hn'
  · apply sub_pos.mp
    rw [show 4*w^2 - N*D = 4*s^2*(3*N^2+1) by unfold D w; ring]
    positivity

variable {ι : Type} [Fintype ι]

/-- The same index works for every edge. The baseline and perturbation
factors can depend on all masses but are independent of the frequency. -/
theorem threshold (a b : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ w D : ℝ, 0 < D → index k * D < 4*w^2 →
      ∀ i, D*|b i| < w^2*a i := by
  obtain ⟨k₀,hk⟩ := exists_nat_gt (∑ i, 4*|b i| / a i)
  refine ⟨k₀,fun k h w D hp hD i => ?_⟩
  have hl : 4*|b i| / a i ≤ ∑ j, 4*|b j| / a j :=
    Finset.single_le_sum (f := fun j => 4*|b j| / a j)
      (fun j _ => div_nonneg (by positivity) (ha j).le) (Finset.mem_univ i)
  have hm : (k₀:ℝ) ≤ k := by exact_mod_cast h
  have hn : 4*|b i| < index k * a i := by
    rw [← div_lt_iff₀ (ha i)]
    unfold index; linarith [Nat.cast_nonneg (α := ℝ) k]
  linarith only [mul_lt_mul_of_pos_left hn hp,mul_lt_mul_of_pos_right hD (ha i)]

assert_kernel_only pair
assert_kernel_only triple
assert_kernel_only threshold
end TetraStereo.Engine.RingSaddle.Passage.Tuning
end
