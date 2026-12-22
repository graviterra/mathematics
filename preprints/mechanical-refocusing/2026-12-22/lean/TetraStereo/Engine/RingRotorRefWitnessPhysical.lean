import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessResult
import TetraStereo.Engine.RingRotorRefWitnessAxis
import TetraStereo.Engine.RingRotorRefModalCertificate

/-! # Single-input orders on the actual mass-weighted network -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open Multi
variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable (Y) [Nontrivial Y]

theorem detection (h : B.Joined Finset.univ) :
    ∃ p : MvPolynomial ι ℝ, p ≠ 0 ∧ Dense {w | MvPolynomial.eval w p ≠ 0} ∧
      (∃ w, (∀ i, 0 < w i) ∧ MvPolynomial.eval w p ≠ 0) ∧
      ∀ (I K : ι → Finset ℝ) (e f : ι → ℝ → Bond (Pos Ω Y) Y) (k : ι → ℝ)
        (P : Pos Ω Y →L[ℝ] Pos Ω Y) (hp : P.toLinearMap.IsSymmetric)
        (L : Set ℝ) (h : ℝ) (r : ℕ),
      Valid (B.edge Y) I e → Valid (B.edge Y) K f → h ∈ L → h ≠ 0 → 1 ≤ r →
      MvPolynomial.eval (effective k I e) p ≠ 0 → (∀ i, (I i).card ≤ r) →
      ((∀ i, (K i).card ≤ r) →
        (observation (field I e (linearBonds (B.edge Y) k)) L = observation (field K f P) L ↔
          Measured L (4*r) I e K f (linearBonds (B.edge Y) k) P
            (linearBonds_symm (B.edge Y) k) hp)) ∧
      (observation (field I e (linearBonds (B.edge Y) k)) L = observation (field K f P) L ↔
        Measured L (4*r+2) I e K f (linearBonds (B.edge Y) k) P
          (linearBonds_symm (B.edge Y) k) hp) := by
  obtain ⟨w,hw,hr⟩ := B.universal h
  have rank := (certified _ _ _).mpr hr
  refine ⟨_,B.witness h,dense_poly rank,⟨w,hw,rank⟩,?_⟩
  obtain ⟨y,hy⟩ := exists_ne (0:Y)
  have fr := B.edge_frame (norm_smul_inv_norm (𝕜 := ℝ) hy)
  intro I K e f k P hp L t r hI hK hl hn hrank nz cap
  exact ⟨fun hc => fr.two_sided hI hK hp hl hn hrank (fun i => ⟨cap i,hc i⟩) nz,
    fr.one_sided hI hK hp hl hn hrank cap nz⟩

assert_kernel_only detection
end TetraStereo.Engine.RingSaddle.Passage.Network
end
