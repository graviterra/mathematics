import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessMeasure
import TetraStereo.Engine.RingRotorRefWitnessSimple

/-! # A simple-spectrum open dense locus of full product measure -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open MeasureTheory Set

theorem robust [Nonempty Ω] (h : B.Joined Finset.univ) :
    ∃ a : Fin (Fintype.card Ω - 1) → ι, ∃ p : MvPolynomial ι ℝ, p ≠ 0 ∧
      IsOpen {w | MvPolynomial.eval w p ≠ 0} ∧ Dense {w | MvPolynomial.eval w p ≠ 0} ∧
      (∃ w, (∀ i, 0 < w i) ∧ MvPolynomial.eval w p ≠ 0) ∧
      (∀ (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NoAtoms (μ i)],
        ∀ᵐ w ∂Measure.pi μ, MvPolynomial.eval w p ≠ 0) ∧
      ∀ w, MvPolynomial.eval w p ≠ 0 → Function.Injective (spectrumOf B.vec w) ∧
        (Multi.Modal.selected B.vec a w).det ≠ 0 ∧ PairRank (profiles (degree Ω) B.vec w) ∧
        ∀ (n : ℕ) (b : Fin n → Ω → ℝ) (u : Fin n → ℝ), Modes B.vec w b u →
          FourthRank (coordinates B.vec b) := by
  obtain ⟨a,p,hp,_,_,rank⟩ := B.joint h
  obtain ⟨w,_,hi,_⟩ := B.simple_witness h
  let q := B.discriminant * p
  have nz : B.discriminant ≠ 0 := fun e =>
    (B.discriminant_iff w).mpr hi (by rw [e,map_zero])
  have nq : q ≠ 0 := mul_ne_zero nz hp
  have u : Often (fun y => MvPolynomial.eval y q ≠ 0) := ⟨q,nq,fun _ hz => hz⟩
  obtain ⟨z,hz,he⟩ := u.pick
  refine ⟨a,q,nq,isOpen_ne_fun q.continuous_eval continuous_const,
    generic_poly nq,⟨z,hz,he⟩,fun μ _ _ => typical μ he,?_⟩
  intro x hx
  unfold q at hx
  rw [map_mul,mul_ne_zero_iff,B.discriminant_iff] at hx
  exact ⟨hx.1,rank x hx.2⟩

assert_kernel_only robust
end TetraStereo.Engine.RingSaddle.Passage.Network
end
