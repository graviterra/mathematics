import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefWitnessTree
import TetraStereo.Engine.RingRotorRefWitnessInduction

/-! # The graph certificate is a nonzero polynomial for every fixed system of masses -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

abbrev degree (Ω : Type) [Fintype Ω] := Fintype.card Ω + 1

theorem whole (w : ι → ℝ) : B.block Finset.univ w = stiffness B.vec w := by
  rw [block,show B.part Finset.univ w = w by funext i; simp [part]]

theorem universal (h : B.Joined Finset.univ) :
    ∃ w, (∀ i, 0 < w i) ∧ PairRank (profiles (degree Ω) B.vec w) := by
  obtain ⟨w,hw,r⟩ := (B.all_pairs h).pick
  refine ⟨w,hw,fun c hc i => r c ?_ i (by simp)⟩
  intro p q
  simpa only [row,reading,whole,show B.edges Finset.univ = Finset.univ by ext; simp] using hc p q

theorem witness (h : B.Joined Finset.univ) : certificate (Fintype.card Ω + 1) B.vec ≠ 0 := by
  obtain ⟨w,_,r⟩ := B.universal h
  exact proper_certificate r

theorem joint (h : B.Joined Finset.univ) :
    ∃ a : Fin (Fintype.card Ω - 1) → ι, ∃ p : MvPolynomial ι ℝ, p ≠ 0 ∧
      Dense {w | MvPolynomial.eval w p ≠ 0} ∧
      (∃ w, (∀ i, 0 < w i) ∧ MvPolynomial.eval w p ≠ 0) ∧
      ∀ w, MvPolynomial.eval w p ≠ 0 →
        (Multi.Modal.selected B.vec a w).det ≠ 0 ∧ PairRank (profiles (degree Ω) B.vec w) ∧
        ∀ (n : ℕ) (b : Fin n → Ω → ℝ) (μ : Fin n → ℝ), Modes B.vec w b μ →
          FourthRank (coordinates B.vec b) := by
  obtain ⟨a,ha⟩ := B.independent h
  let p := (minorCertificate B.vec a) * certificate (degree Ω) B.vec
  have ne : p ≠ 0 := mul_ne_zero (minor_nonzero ha) (B.witness h)
  have ne' : Often (fun w => MvPolynomial.eval w p ≠ 0) := ⟨p,ne,fun _ h => h⟩
  refine ⟨a,p,ne,generic_poly ne,ne'.pick,?_⟩
  intro w hz
  rw [show p = (minorCertificate B.vec a) * certificate (degree Ω) B.vec from rfl,
    map_mul,mul_ne_zero_iff,minor_eval,certified] at hz
  exact ⟨hz.1,hz.2,fun _ _ _ r => r.fourth hz.2⟩

assert_kernel_only whole
assert_kernel_only universal
assert_kernel_only witness
assert_kernel_only joint
end TetraStereo.Engine.RingSaddle.Passage.Network
end
