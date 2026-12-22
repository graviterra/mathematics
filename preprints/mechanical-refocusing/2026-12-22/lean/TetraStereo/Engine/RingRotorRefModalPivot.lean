import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalStar

/-! # A structural two-edge extension beyond forests -/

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

variable [DecidableEq ι] {q : Bool → σ → ℝ}

omit [Fintype κ] in
theorem reading_single (hn : 0 < n) (i : ι) (j : κ) :
    readings (n+1) u (Pi.single i 1) v ⟨1,by omega⟩ j = (u i ⬝ᵥ v j)^2 := by
  simp only [readings,pow_one,stiffness_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [dotProduct_smul,dotProduct_comm (v j),smul_eq_mul,Pi.single_eq_same]
    ring
  intro e _ he
  rw [Pi.single_eq_of_ne he,zero_mul,zero_smul]

omit [Fintype ι] [Fintype σ] [DecidableEq σ] [DecidableEq ι] in
theorem off_space {x : σ → ℝ} (h : ∀ c, basisMatrix u a *ᵥ c ≠ x) : x ≠ (0 : σ → ℝ) := by
  intro hz
  exact h 0 (by rw [mulVec_zero,hz])

theorem pivot_sep (hn : 0 < n) (i : ι) (hx : u i ⬝ᵥ q true ≠ 0)
    (hy : u i ⬝ᵥ q false = 0) (h : q false ≠ 0) :
    Separates (n+1) u (Pi.single i 1) q := by
  intro c hc
  have e := hc ⟨1,by omega⟩
  rw [Fintype.sum_bool,reading_single hn,reading_single hn,hy] at e
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at e
  have he := (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ hx)
  have e₀ := hc ⟨0,by omega⟩
  rw [Fintype.sum_bool] at e₀
  simp only [he,zero_mul,zero_add,readings,pow_zero,one_mulVec] at e₀
  have hf := (mul_eq_zero.mp e₀).resolve_right (mt dotProduct_self_eq_zero.mp h)
  exact fun b => by cases b <;> assumption

/-- A vertex attached to two old sites. One old edge incident to just
the first site suffices, with no hypothesis on either new stiffness. -/
theorem Covers.two (s : Covers u a) (hn : 0 < n) (old : certificate n u ≠ 0)
    (new : ∀ i c, basisMatrix u a *ᵥ c ≠ q i)
    (i : ι) (hx : u i ⬝ᵥ q true ≠ 0) (hy : u i ⬝ᵥ q false = 0) :
    certificate (n+1) (Sum.elim u q) ≠ 0 :=
  s.extend old new (pivot_sep hn i hx hy (off_space (new false)))

assert_kernel_only reading_single
assert_kernel_only pivot_sep
assert_kernel_only Covers.two
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
