import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalSpanning

/-! # Scalings and independent sign symmetries of modal polynomials -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

namespace Average
open MvPolynomial Radial
variable {κ : Type} {p : MvPolynomial κ ℝ} {C : κ → ℝ → ℝ}

def weighted (p : MvPolynomial κ ℝ) (a : (κ →₀ ℕ) → ℝ) : MvPolynomial κ ℝ :=
  ∑ d ∈ p.support, monomial d (p.coeff d * a d)

def power (d : κ →₀ ℕ) (x : κ → ℝ) : ℝ := ∏ i ∈ d.support, x i ^ d i

theorem weight_coeff (p : MvPolynomial κ ℝ) (a : (κ →₀ ℕ) → ℝ) (d : κ →₀ ℕ)
    (hd : d ∈ p.support) : (weighted p a).coeff d = p.coeff d * a d := by
  classical
  rw [weighted,coeff_sum,Finset.sum_eq_single_of_mem d hd]
  · simp
  intro b _ hb
  simp [coeff_monomial,hb]

theorem weight_eval (p : MvPolynomial κ ℝ) (a : (κ →₀ ℕ) → ℝ) (x : κ → ℝ) :
    eval x (weighted p a) = ∑ d ∈ p.support, p.coeff d * a d * power d x := by
  simp [weighted,map_sum,eval_monomial,power,Finsupp.prod]

theorem scale_eval (p : MvPolynomial κ ℝ) (s x : κ → ℝ) :
    eval (fun i => s i * x i) p =
      ∑ d ∈ p.support, p.coeff d * power d s * power d x := by
  rw [eval_eq]
  simp only [power,mul_pow,Finset.prod_mul_distrib,mul_assoc]

variable [DecidableEq κ]

def sign (i j : κ) : ℝ := if j = i then -1 else 1

def Invariant (p : MvPolynomial κ ℝ) : Prop :=
  ∀ i x, eval (fun j => sign i j * x j) p = eval x p

theorem Invariant.even (h : Invariant p) (d : κ →₀ ℕ) (hd : d ∈ p.support) (i : κ) :
    Even (d i) := by
  have e : weighted p (fun m => power m (sign i)) = p := by
    apply MvPolynomial.funext
    intro x
    rw [weight_eval,← scale_eval,h i x]
  have hr := weight_coeff p (fun m => power m (sign i)) d hd
  rw [e] at hr
  rcases Nat.even_or_odd (d i) with he|ho
  · exact he
  have hi : i ∈ d.support := Finsupp.mem_support_iff.mpr (by obtain ⟨k,hk⟩ := ho; omega)
  have hp : power d (sign i) = -1 := by
    rw [power,Finset.prod_eq_single_of_mem i hi]
    · simpa [sign] using (ho.neg_one_pow (α := ℝ))
    intro j _ hj
    simp [sign,hj]
  simp only [hp] at hr
  exact False.elim ((mem_support_iff.mp hd) (by linarith))

assert_kernel_only weight_coeff
assert_kernel_only weight_eval
assert_kernel_only scale_eval
assert_kernel_only Invariant.even
end Average

end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
