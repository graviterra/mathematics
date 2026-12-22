import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalGram

/-! # The basis-free stiffness test and its spectral interpretation -/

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

/-- The vectors may be the mass-weighted incidence vectors of any graph. -/
def stiffness (u : ι → σ → R) (w : ι → R) : Matrix σ σ R :=
  Matrix.of fun x y => ∑ e, w e * u e x * u e y

def profiles (n : ℕ) (u : ι → σ → R) (w : ι → R) (p : Fin n) (e : ι) : R :=
  u e ⬝ᵥ (stiffness u w ^ (p : ℕ)) *ᵥ u e

omit [Fintype σ] [DecidableEq σ] in
theorem map_stiffness (g : R →+* S) (u : ι → σ → R) (w : ι → R) :
    (stiffness u w).map g =
      stiffness (fun e i => g (u e i)) (fun e => g (w e)) := by
  ext i j
  simp [stiffness]

theorem map_profiles (g : R →+* S) (n : ℕ) (u : ι → σ → R) (w : ι → R) :
    (fun p e => g (profiles n u w p e)) =
      profiles n (fun e i => g (u e i)) (fun e => g (w e)) := by
  funext p e
  unfold profiles
  rw [← map_stiffness,← Matrix.map_pow]
  simp [dotProduct,mulVec]

def coordinates (u : ι → σ → ℝ) (b : Fin n → σ → ℝ) (i : Fin n) (e : ι) : ℝ :=
  u e ⬝ᵥ b i

/-- Only the edge vectors need to be expanded by the chosen modes. In
particular the translation mode can be dropped in the graph application. -/
structure Modes (u : ι → σ → ℝ) (w : ι → ℝ) (b : Fin n → σ → ℝ) (μ : Fin n → ℝ) : Prop where
  eigen : ∀ i, stiffness u w *ᵥ b i = μ i • b i
  expansion : ∀ e, u e = ∑ i, coordinates u b i e • b i

theorem Modes.power (r : Modes u w b μ) (i : Fin n) (p : ℕ) :
    stiffness u w ^ p *ᵥ b i = μ i ^ p • b i := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,r.eigen,smul_smul,pow_succ]

theorem Modes.transform (r : Modes u w b μ) :
    profiles n u w = transform μ (fun i e => (coordinates u b i e)^2) := by
  funext p e
  have he : (stiffness u w ^ (p : ℕ)) *ᵥ u e =
      ∑ i, coordinates u b i e • (μ i ^ (p : ℕ) • b i) := by
    refine (congrArg (fun v => stiffness u w ^ (p : ℕ) *ᵥ v) (r.expansion e)).trans ?_
    simp only [mulVec_sum,mulVec_smul,r.power]
  rw [profiles,he,dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [coordinates,dotProduct_smul,smul_eq_mul]
  ring

theorem Modes.rank (r : Modes u w b μ) (hp : PairRank (profiles n u w)) :
    FourthRank (coordinates u b) :=
  PairRank.modal (r.transform ▸ hp)

theorem Modes.rank_simple (r : Modes u w b μ) (hμ : Function.Injective μ) :
    PairRank (profiles n u w) ↔ FourthRank (coordinates u b) := by
  refine ⟨r.rank,fun hp => ?_⟩
  rw [r.transform]
  exact hp.polynomial hμ

assert_kernel_only map_stiffness
assert_kernel_only map_profiles
assert_kernel_only Modes.power
assert_kernel_only Modes.transform
assert_kernel_only Modes.rank
assert_kernel_only Modes.rank_simple
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
