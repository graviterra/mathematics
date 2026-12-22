import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalPolynomial

/-! # Generic full rank of stiffness profiles from a nonsingular point -/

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

open Matrix Polynomial
variable {σ : Type} [Fintype σ] [DecidableEq σ] {u : Fin n → σ → ℝ} {w : Fin n → ℝ}
    {M : Matrix σ σ ℝ} {U : Matrix σ (Fin n) ℝ} {V : Matrix (Fin n) σ ℝ}
    {x : σ → ℝ}

def Full (u : Fin n → σ → ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ c : Fin n → ℝ, (∀ p : Fin n, ∑ i, c i * profiles n u w p i = 0) → ∀ i, c i = 0

theorem full_iff (u : Fin n → σ → ℝ) (w : Fin n → ℝ) :
    Full u w ↔ (Matrix.of (profiles n u w)).det ≠ 0 := by
  have e (c : Fin n → ℝ) (p : Fin n) :
      (Matrix.of (profiles n u w) *ᵥ c) p = ∑ i, c i * profiles n u w p i := by
    simp only [mulVec,dotProduct,of_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (profiles n u w p i) (c i)
  constructor
  · intro k h
    obtain ⟨c,hc,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    exact hc (funext (k c (fun p => (e c p).symm.trans (congrFun hz p))))
  intro k c h
  by_contra ne
  exact k (Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨c,fun he => ne (congrFun he),funext fun p => (e c p).trans (h p)⟩)

def fullCertificate (u : Fin n → σ → ℝ) : MvPolynomial (Fin n) ℝ :=
  (Matrix.of (profiles n (fun e i => MvPolynomial.C (u e i)) MvPolynomial.X)).det

theorem fullCertificate_iff (u : Fin n → σ → ℝ) (w : Fin n → ℝ) :
    MvPolynomial.eval w (fullCertificate u) ≠ 0 ↔ Full u w := by
  rw [fullCertificate,RingHom.map_det,full_iff]
  have he := map_profiles (MvPolynomial.eval w) n
    (fun e i => MvPolynomial.C (u e i)) MvPolynomial.X
  simp only [MvPolynomial.eval_C,MvPolynomial.eval_X] at he
  rw [← he]
  rfl

theorem Full.generic (h : Full u w) : Dense {v | Full u v} := by
  simpa only [fullCertificate_iff] using dense_poly ((fullCertificate_iff _ _).mpr h)

theorem Full.positive (h : Full u w) : ∃ v, (∀ i, 0 < v i) ∧ Full u v := by
  have op : IsOpen (⋂ i, {x : Fin n → ℝ | 0 < x i}) :=
    isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  obtain ⟨v,hv,he⟩ := h.generic.inter_open_nonempty _ op
    ⟨fun _ => 1,mem_iInter.mpr fun _ => (show (0:ℝ) < 1 by exact zero_lt_one)⟩
  exact ⟨v,mem_iInter.mp hv,he⟩

theorem Full.pair (h : Full u w) (hi : LinearIndependent ℝ u) :
    PairRank (profiles n u w) := by
  intro c hc i
  let p : Fin n := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  have he := h (fun e => c e * profiles n u w p e) (hc p) i
  simp only [profiles,p,pow_zero,one_mulVec] at he
  exact (mul_eq_zero.mp he).resolve_right (mt dotProduct_self_eq_zero.mp (hi.ne_zero i))

assert_kernel_only full_iff
assert_kernel_only fullCertificate_iff
assert_kernel_only Full.generic
assert_kernel_only Full.positive
assert_kernel_only Full.pair
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
