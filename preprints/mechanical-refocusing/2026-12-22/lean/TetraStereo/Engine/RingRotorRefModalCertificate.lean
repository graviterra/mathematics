import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalPhysical
import TetraStereo.Engine.RingRotorRefModalIncidence

/-! # The graph test with explicit polynomial in physical spring constants -/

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
variable {D : (σ → ℝ) →ₗ[ℝ] X} {y : ι → Y} {k : ι → ℝ}

variable [DecidableEq ι]

theorem Frame.two_sided (fr : Frame J u D y)
    (he : Valid J I e) (hf : Valid J K f) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) (hr : 1 ≤ r)
    (cap : ∀ i, (I i).card ≤ r ∧ (K i).card ≤ r)
    (rank : MvPolynomial.eval (effective k I e) (certificate n u) ≠ 0) :
    observation (field I e (linearBonds J k)) L = observation (field K f P) L ↔
      Measured L (4*r) I e K f (linearBonds J k) P (linearBonds_symm J k) hp := by
  obtain ⟨v,μ,d,ax⟩ := fr.axes he ((certified _ _ _).mp rank)
  exact ax.two_sided he hf (linearBonds_symm J k) hp hl hn hr cap

theorem Frame.one_sided (fr : Frame J u D y)
    (he : Valid J I e) (hf : Valid J K f) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) (hr : 1 ≤ r)
    (cap : ∀ i, (I i).card ≤ r)
    (rank : MvPolynomial.eval (effective k I e) (certificate n u) ≠ 0) :
    observation (field I e (linearBonds J k)) L = observation (field K f P) L ↔
      Measured L (4*r+2) I e K f (linearBonds J k) P (linearBonds_symm J k) hp := by
  obtain ⟨v,μ,d,ax⟩ := fr.axes he ((certified _ _ _).mp rank)
  exact ax.one_sided he hf (linearBonds_symm J k) hp hl hn hr cap

variable {a b : Fin n → σ} {m : σ → ℝ}
  {J' : Fin n → X →L[ℝ] Y} {y' : Fin n → Y}

/-- For any positive-mass forest with a leaf ordering there is one proper
algebraic exception independent of the schedule, scale counts and rival.
Its complement is dense and meets the positive orthant. -/
theorem LeafOrder.detection (order : LeafOrder a b) (mass : ∀ i, 0 < m i)
    (fr : Frame J' (incidence a b m) D y') :
    ∃ p : MvPolynomial (Fin n) ℝ, p ≠ 0 ∧ Dense {w | MvPolynomial.eval w p ≠ 0} ∧
      (∃ w, (∀ i, 0 < w i) ∧ MvPolynomial.eval w p ≠ 0) ∧
      ∀ (I K : Fin n → Finset ℝ) (e f : Fin n → ℝ → Bond X Y) (k : Fin n → ℝ)
        (P : X →L[ℝ] X) (hp : P.toLinearMap.IsSymmetric) (L : Set ℝ) (h : ℝ) (r : ℕ),
      Valid J' I e → Valid J' K f → h ∈ L → h ≠ 0 → 1 ≤ r →
      MvPolynomial.eval (effective k I e) p ≠ 0 → (∀ i, (I i).card ≤ r) →
      ((∀ i, (K i).card ≤ r) →
        (observation (field I e (linearBonds J' k)) L = observation (field K f P) L ↔
          Measured L (4*r) I e K f (linearBonds J' k) P (linearBonds_symm J' k) hp)) ∧
      (observation (field I e (linearBonds J' k)) L = observation (field K f P) L ↔
        Measured L (4*r+2) I e K f (linearBonds J' k) P (linearBonds_symm J' k) hp) := by
  obtain ⟨w,hw,he⟩ := order.positive mass
  refine ⟨certificate n (incidence a b m),(order.generic mass).1,dense_poly he,
    ⟨w,hw,he⟩,?_⟩
  intro I K e f k P hp L h r hI hK hl hn hr rank cap
  exact ⟨fun hc => fr.two_sided hI hK hp hl hn hr (fun i => ⟨cap i,hc i⟩) rank,
    fr.one_sided hI hK hp hl hn hr cap rank⟩

assert_kernel_only Frame.two_sided
assert_kernel_only Frame.one_sided
assert_kernel_only LeafOrder.detection
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
