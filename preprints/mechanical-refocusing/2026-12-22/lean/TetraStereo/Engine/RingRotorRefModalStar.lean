import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalAttachment

/-! # A polynomial extension criterion for several edges at once -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 250000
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

def readMatrix (n : ℕ) (u : ι → σ → R) (w : ι → R) (v : κ → σ → R) :
    Matrix (Fin n) κ R :=
  Matrix.of fun p i => v i ⬝ᵥ stiffness u w ^ (p : ℕ) *ᵥ v i

def starPolynomial [DecidableEq κ] (n : ℕ) (u : ι → σ → ℝ) (v : κ → σ → ℝ) :
    MvPolynomial ι ℝ :=
  let M := readMatrix n (fun i j => MvPolynomial.C (u i j)) MvPolynomial.X
    (fun i j => MvPolynomial.C (v i j))
  (Mᵀ * M).det

theorem star_iff [DecidableEq κ] (n : ℕ) (u : ι → σ → ℝ) (w : ι → ℝ) (v : κ → σ → ℝ) :
    MvPolynomial.eval w (starPolynomial n u v) ≠ 0 ↔ Separates n u w v := by
  let B := readMatrix n u w v
  have gram : MvPolynomial.eval w (starPolynomial n u v) = (Bᵀ * B).det := by
    unfold starPolynomial
    dsimp only
    rw [RingHom.map_det]
    congr 1
    ext i j
    have pw (p : ℕ) (a b : σ) : MvPolynomial.eval w
        ((stiffness (fun i j => MvPolynomial.C (u i j)) MvPolynomial.X ^ p) a b) =
        (stiffness u w ^ p) a b := by
      change ((stiffness (fun i j => MvPolynomial.C (u i j)) MvPolynomial.X ^ p).map
        (MvPolynomial.eval w)) a b = _
      rw [Matrix.map_pow,map_stiffness]
      simp
    simp [B,Matrix.mul_apply,readMatrix,dotProduct,mulVec,pw]
  have nul (c : κ → ℝ) : B *ᵥ c = 0 ↔ ∀ p, ∑ i, c i * readings n u w v p i = 0 := by
    have h (p : Fin n) : (B *ᵥ c) p = ∑ i, c i * readings n u w v p i := by
      simp only [mulVec,dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact mul_comm _ _
    rw [funext_iff]
    simp only [h,Pi.zero_apply]
  rw [gram]
  constructor
  · intro h c hc
    by_contra hn
    apply h
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨c,fun e => hn (congrFun e),?_⟩
    rw [← mulVec_mulVec,(nul c).mpr hc,mulVec_zero]
  intro h e
  obtain ⟨c,hc,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  rw [← mulVec_mulVec,mulVec_transpose] at hz
  have hh : B *ᵥ c = 0 := by
    rw [← dotProduct_self_eq_zero,dotProduct_mulVec,hz,zero_dotProduct]
  exact hc (funext (h c ((nul c).mp hh)))

theorem proper_certificate [DecidableEq ι] (h : PairRank (profiles n u w)) :
    certificate n u ≠ 0 := by
  intro eq
  exact ((certified n u w).mpr h) (by rw [eq,map_zero])

theorem simultaneous [DecidableEq ι] [DecidableEq κ]
    (old : certificate n u ≠ 0)
    (sep : Separates (n+1) u w v) :
    ∃ z, (∀ i, 0 < z i) ∧ PairRank (profiles n u z) ∧ Separates (n+1) u z v := by
  have hs : starPolynomial (n+1) u v ≠ 0 := by
    intro hz
    exact ((star_iff _ _ _ _).mpr sep) (by rw [hz,map_zero])
  have gd : Dense {z | PairRank (profiles n u z) ∧ Separates (n+1) u z v} := by
    simpa only [map_mul,mul_ne_zero_iff,certified,star_iff] using
      generic_poly (mul_ne_zero old hs)
  have op : IsOpen (⋂ i, {x : ι → ℝ | 0 < x i}) :=
    isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  obtain ⟨z,hz,hp,hq⟩ := gd.inter_open_nonempty _ op
    ⟨fun _ => 1,mem_iInter.mpr fun _ => (show (0:ℝ) < 1 by exact zero_lt_one)⟩
  exact ⟨z,mem_iInter.mp hz,hp,hq⟩

theorem Covers.extend [DecidableEq ι] [DecidableEq κ]
    (s : Covers u a) (old : certificate n u ≠ 0)
    (new : ∀ i c, basisMatrix u a *ᵥ c ≠ v i)
    (sep : Separates (n+1) u w v) :
    certificate (n+1) (Sum.elim u v) ≠ 0 := by
  obtain ⟨z,hz,hp,hq⟩ := simultaneous old sep
  exact proper_certificate (s.attach hz hp new hq)

assert_kernel_only star_iff
assert_kernel_only simultaneous
assert_kernel_only Covers.extend
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
