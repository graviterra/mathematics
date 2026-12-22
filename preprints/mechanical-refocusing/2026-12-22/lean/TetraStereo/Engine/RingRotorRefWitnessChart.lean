import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessBase

/-! # An explicit invertible chart for a regular simplex -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

namespace Chart
def diag (h : ℝ) := (1+h)^2 * ((1+h)^2 - 1)
def rest (h : ℝ) := h^2 * (h^2 - 1)

theorem exists_chart (n : ℕ) :
    ∃ h : ℝ, (n : ℝ)*h^2 + 2*h = 1 ∧ diag h ≠ rest h ∧
      diag h - rest h + (n:ℝ)*rest h ≠ 0 := by
  let x := Real.sqrt ((n:ℝ)+1)
  have hx : 0 < x := by unfold x; positivity
  have hx2 : x^2 = (n:ℝ)+1 := Real.sq_sqrt (by positivity)
  let h := (1+x)⁻¹
  have hh : 0 < h := by unfold h; positivity
  have h1 : h*(1+x) = 1 := inv_mul_cancel₀ (by positivity)
  have eq : (n:ℝ)*h^2+2*h = 1 := by
    linear_combination (h*(1+x) + 1 - 2*h) * h1 - h^2 * hx2
  refine ⟨h,eq,?_,?_⟩
  · apply sub_ne_zero.mp
    rw [show diag h - rest h = 2*h*(h+1)*(1+2*h) by unfold diag rest; ring]
    positivity
  have e : diag h - rest h + (n:ℝ)*rest h = (h+1)*(2*h^2+5*h-1) := by
    unfold diag rest
    linear_combination (h^2-1)*eq
  rw [e]
  apply mul_ne_zero (by positivity)
  intro z
  have t : (n:ℝ)-5 = 3*x := by
    linear_combination -(1+x)^2*z + (2*h*(1+x)+2+5*(1+x))*h1 - hx2
  have a : (n:ℝ)^2 - 19*n + 16 = 0 := by
    linear_combination ((n:ℝ)-5+3*x)*t + 9*hx2
  rcases le_or_gt n 0 with b|b
  · have : n = 0 := by omega
    subst n
    norm_num at a
  rcases le_or_gt n 18 with k|k
  · have hb : (1:ℝ) ≤ n := by exact_mod_cast b
    have hk : (n:ℝ) ≤ 18 := by exact_mod_cast k
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hk)]
  have hk : (19:ℝ) ≤ n := by exact_mod_cast k
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (Nat.cast_nonneg (α := ℝ) n)]

omit [Fintype Ω] in
theorem solve {h : ℝ} {t : Ω → ℝ}
    (e : diag h ≠ rest h) (ne : diag h - rest h + (S.card:ℝ)*rest h ≠ 0)
    (eq : ∀ i ∈ S, ∑ j ∈ S, t j * (if i = j then diag h else rest h) = 0) :
    ∀ i ∈ S, t i = 0 := by
  let z := ∑ j ∈ S, t j
  have f (i : Ω) (hi : i ∈ S) : t i * (diag h - rest h) + z * rest h = 0 := by
    rw [← eq i hi]
    simp only [show z = ∑ j ∈ S, t j from rfl,Finset.sum_mul]
    have d : t i * (diag h - rest h) =
        ∑ j ∈ S, if i = j then t j * (diag h - rest h) else 0 := by simp [hi]
    rw [d,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split <;> ring
  have k : z * (diag h - rest h + (S.card:ℝ)*rest h) = 0 := by
    have g := Finset.sum_eq_zero f
    rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,nsmul_eq_mul] at g
    unfold z at *
    linear_combination g
  have hz := (mul_eq_zero.mp k).resolve_right ne
  intro i hi
  have g := f i hi
  rw [hz,zero_mul,add_zero] at g
  exact (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr e)
end Chart

assert_kernel_only Chart.exists_chart
assert_kernel_only Chart.solve
end TetraStereo.Engine.RingSaddle.Passage.Network
end
