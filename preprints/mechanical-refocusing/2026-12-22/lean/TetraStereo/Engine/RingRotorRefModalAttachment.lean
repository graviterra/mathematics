import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalCompress

/-! # Extending the fourth-rank test by an entire star of new edges -/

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

variable {κ : Type} {d : Fin n → ι → ℝ} {z x : Fin n → ι → ℝ} {μ : Fin n → ℝ}
    {c : ι → ℝ}
open Matrix
variable {R S : Type} [CommRing R] [CommRing S]
    {σ : Type} [Fintype σ] [DecidableEq σ] {u : ι → σ → ℝ} {w : ι → ℝ}
    {b : Fin n → σ → ℝ}
variable {a : Fin n → ι}
variable [Fintype κ] {v : κ → σ → ℝ}

def readings (n : ℕ) (u : ι → σ → ℝ) (w : ι → ℝ) (v : κ → σ → ℝ)
    (p : Fin n) (j : κ) : ℝ := v j ⬝ᵥ stiffness u w ^ (p : ℕ) *ᵥ v j

def Separates (n : ℕ) (u : ι → σ → ℝ) (w : ι → ℝ) (v : κ → σ → ℝ) : Prop :=
  ∀ c : κ → ℝ, (∀ p : Fin n, ∑ i, c i * readings n u w v p i = 0) → ∀ i, c i = 0

omit [Fintype σ] [DecidableEq σ] in
theorem stiffness_sum (u : ι → σ → ℝ) (v : κ → σ → ℝ) (w : ι → ℝ) :
    stiffness (Sum.elim u v) (Sum.elim w (fun _ => 0)) = stiffness u w := by
  ext i j
  simp [stiffness,Fintype.sum_sum_type]

/-- At zero new stiffness, contract the pairwise profile relation in
one variable with the old characteristic polynomial. Only the new
columns survive. The other variable tests an ordinary rectangular rank. -/
theorem Covers.attach (s : Covers u a) (hw : ∀ i, 0 < w i)
    (old : PairRank (profiles n u w))
    (new : ∀ i c, basisMatrix u a *ᵥ c ≠ v i)
    (sep : Separates (n+1) u w v) :
    PairRank (profiles (n+1) (Sum.elim u v) (Sum.elim w (fun _ => 0))) := by
  obtain ⟨q,hq,hz,hn⟩ := s.detector hw
  intro c hc
  unfold Vanish profiles at hc
  rw [stiffness_sum] at hc
  let M := stiffness u w
  let T := Polynomial.aeval M q
  have hz' (i : ι) : T *ᵥ u i = 0 := hz i
  have fresh (i : κ) : c (Sum.inr i) = 0 := by
    have hnew := hn (v i) (new i)
    refine (mul_eq_zero.mp
      (sep (fun j => c (Sum.inr j) * (v j ⬝ᵥ T *ᵥ v j)) ?_ i)).resolve_right hnew
    intro p
    have h := polynomial_vanish (M := M) (d := Sum.elim u v)
      (fun j => c j * (Sum.elim u v j ⬝ᵥ M^(p : ℕ) *ᵥ Sum.elim u v j)) (hc p) q hq
    rw [Fintype.sum_sum_type] at h
    change (∑ i, c (Sum.inl i) * (u i ⬝ᵥ M^(p : ℕ) *ᵥ u i) * (u i ⬝ᵥ T *ᵥ u i)) +
      (∑ j, c (Sum.inr j) * readings (n+1) u w v p j * (v j ⬝ᵥ T *ᵥ v j)) = 0 at h
    simp only [hz',dotProduct_zero,mul_zero,Finset.sum_const_zero,zero_add] at h
    simp_rw [mul_right_comm (c _) (_ ⬝ᵥ T *ᵥ _)]
    exact h
  refine Sum.rec (fun i => old (fun i => c (Sum.inl i)) ?_ i) fresh
  intro p r
  have h := hc p.castSucc r.castSucc
  rw [Fintype.sum_sum_type] at h
  simp only [fresh,zero_mul,Finset.sum_const_zero,add_zero] at h
  exact h

assert_kernel_only stiffness_sum
assert_kernel_only Covers.attach
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
