import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessDiagonal

/-! # Coordinate tests from a complete diagonal pencil -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

def square (f : Ω → Ω → ℝ) (i : Ω) (j : ι) := (B.vec j ⬝ᵥ f i)^2

variable {f : Ω → Ω → ℝ} {u : Ω → ℝ}
theorem test (orth : ∀ i ∈ T, ∀ j ∈ T, f i ⬝ᵥ f j = if i = j then 1 else 0)
    (inj : Function.Injective u) (nz : ∀ i, u i ≠ 0)
    (mat : B.block S w = Chart.system T f u) (c : ι → ℝ)
    (eq : ∀ p, ∑ j ∈ B.edges S, c j * B.row S w p j = 0) :
    ∀ i ∈ T, ∑ j ∈ B.edges S, c j * B.square f i j = 0 := by
  let z (i : Ω) := (∑ j ∈ B.edges S, c j * B.square f i j) * u i
  have e (n : Fin (Fintype.card Ω)) : ∑ i ∈ T, z i * u i ^ n.val = 0 := by
    have g := eq n.succ
    simp only [row,reading,Fin.val_succ,mat,Chart.powers orth,Finset.mul_sum] at g
    rw [Finset.sum_comm] at g
    simp only [z,Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) g
    exact Finset.sum_congr rfl fun j _ => by simp only [square,mul_assoc]
  exact fun i hi => (mul_eq_zero.mp (Chart.vandermonde inj e i hi)).resolve_right (nz i)

omit [DecidableEq ι] in
theorem norm_equal {t : ℝ} (ht : B.same S t) {i : ι} (hi : i ∈ B.edges S) :
    B.vec i ⬝ᵥ B.vec i = 2*t^2 := by
  obtain ⟨l,r⟩ := B.mem_edges.mp hi
  rw [dot_vec,vec_left,vec_right,ht _ l,ht _ r]
  ring

theorem extract {t : ℝ} (ht : B.same S t) (tn : t ≠ 0)
    (orth : ∀ i ∈ T, ∀ j ∈ T, f i ⬝ᵥ f j = if i = j then 1 else 0)
    (inj : Function.Injective u) (nz : ∀ i, u i ≠ 0)
    (mat : B.block S w = Chart.system T f u) {c : ι → ℝ}
    (eq : ∀ p q, ∑ i ∈ B.edges S, c i * B.row S w p i * B.row S w q i = 0) :
    (∀ i ∈ T, ∑ j ∈ B.edges S, c j * B.square f i j * (B.square f i j - t^2) = 0) ∧
      (∀ i ∈ T, ∀ k ∈ T, ∑ j ∈ B.edges S, c j * B.square f i j * B.square f k j = 0) := by
  have mix (p : Depth Ω) (i : Ω) (hi : i ∈ T) :
      ∑ j ∈ B.edges S, c j * B.square f i j * B.row S w p j = 0 := by
    simp_rw [mul_right_comm (c _) (B.square _ _ _)]
    exact B.test orth inj nz mat (fun j => c j * B.row S w p j) (eq p) i hi
  have both := fun i hi => B.test orth inj nz mat (fun j => c j * B.square f i j)
    (fun p => mix p i hi)
  refine ⟨fun i hi => ?_,both⟩
  have e : (∑ j ∈ B.edges S, c j * B.square f i j) * (2*t^2) = 0 := by
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (mix 0 i hi)
    rw [row,reading,Fin.val_zero,pow_zero,one_mulVec,B.norm_equal ht hj]
  have g := (mul_eq_zero.mp e).resolve_right (by positivity)
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,both i hi i hi,g,zero_mul,
    sub_self]

assert_kernel_only square
assert_kernel_only test
assert_kernel_only norm_equal
assert_kernel_only extract
end TetraStereo.Engine.RingSaddle.Passage.Network
end
