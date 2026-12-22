import TetraStereo.KernelOnly
import Mathlib.Topology.Algebra.MvPolynomial
import TetraStereo.Engine.RingRotorRefWitnessResult

/-! # Every independent atomless product avoids the graph exception -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Network
open Matrix Multi.Modal
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq Ω] [DecidableEq ι]
  (B : Network Ω ι) {S T : Finset Ω} {a b d : Ω} {w : ι → ℝ}

open MeasureTheory Set
variable (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)] [∀ i, NoAtoms (μ i)]

omit [Fintype ι] in
theorem finite_slice {p : MvPolynomial ι ℝ} (h : MvPolynomial.eval w p ≠ 0) (i : ι) :
    {t : ℝ | MvPolynomial.eval (Function.update w i t) p = 0}.Finite := by
  let f (j : ι) : Polynomial ℝ := if j = i then Polynomial.X else Polynomial.C (w j)
  let g := MvPolynomial.eval₂Hom Polynomial.C f
  have e (t : ℝ) : (g p).eval t = MvPolynomial.eval (Function.update w i t) p := by
    have e : (Polynomial.evalRingHom t).comp g = MvPolynomial.eval (Function.update w i t) := by
      ext j
      · simp [g]
      by_cases r : j = i <;> simp [g,f,r]
    exact DFunLike.congr_fun e p
  have nz : g p ≠ 0 := by
    intro he
    have t := e (w i)
    rw [he,Polynomial.eval_zero,Function.update_eq_self] at t
    exact h t.symm
  simpa only [Polynomial.IsRoot,e] using Polynomial.finite_setOf_isRoot nz

theorem typical {p : MvPolynomial ι ℝ} (hw : MvPolynomial.eval w p ≠ 0) :
    ∀ᵐ z ∂Measure.pi μ, MvPolynomial.eval z p ≠ 0 := by
  let mix (D : Finset ι) (z : ι → ℝ) (j : ι) := if j ∈ D then z j else w j
  have cont (D) : Continuous (fun z => MvPolynomial.eval (mix D z) p) := by
    apply p.continuous_eval.comp
    apply continuous_pi
    intro j
    by_cases h : j ∈ D
    · simp [mix,h,continuous_apply]
    simp [mix,h,continuous_const]
  suffices H : ∀ D, ∀ᵐ z ∂Measure.pi μ, MvPolynomial.eval (mix D z) p ≠ 0 by
    simpa [mix] using H Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty => simpa [mix] using (Filter.Eventually.of_forall
      (fun _ : ι → ℝ => hw) : ∀ᵐ _ ∂Measure.pi μ, MvPolynomial.eval w p ≠ 0)
  | @insert i D hi ih =>
    let s := {z | MvPolynomial.eval (mix D z) p = 0}ᶜ ∩
      {z | MvPolynomial.eval (mix (insert i D) z) p = 0}
    have ms : MeasurableSet s :=
      (isClosed_eq (cont D) continuous_const).measurableSet.compl.inter
        (isClosed_eq (cont (insert i D)) continuous_const).measurableSet
    have small (z : ι → ℝ) : {t | Function.update z i t ∈ s}.Finite := by
      have a (t : ℝ) : mix D (Function.update z i t) = mix D z := by
        funext j
        by_cases e : j = i <;> simp [mix,e,hi]
      have b (t : ℝ) : mix (insert i D) (Function.update z i t) =
          Function.update (mix D z) i t := by
        funext j
        by_cases e : j = i
        · subst j; simp [mix]
        · simp [mix,e]
      by_cases e : MvPolynomial.eval (mix D z) p = 0
      · simp [s,a,e]
      exact (finite_slice e i).subset fun t ht => by
        change MvPolynomial.eval (Function.update (mix D z) i t) p = 0
        rw [← b]
        exact ht.2
    filter_upwards [ih,Generic.fubini μ i ms small] with z hn hf
    exact fun he => hf ⟨hn,he⟩

theorem almost_rank (h : B.Joined Finset.univ) :
    ∀ᵐ w ∂Measure.pi μ,
      PairRank (profiles (degree Ω) B.vec w) ∧
      ∀ (n : ℕ) (b : Fin n → Ω → ℝ) (l : Fin n → ℝ), Modes B.vec w b l →
        FourthRank (coordinates B.vec b) := by
  obtain ⟨a,p,_,_,⟨z,_,hz⟩,rank⟩ := B.joint h
  filter_upwards [typical μ hz] with w hw
  exact (rank w hw).2

assert_kernel_only finite_slice
assert_kernel_only typical
assert_kernel_only almost_rank
end TetraStereo.Engine.RingSaddle.Passage.Network
end
