import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalStiffness

/-! # Genericity of the graph rank test from a simple witness -/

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

variable [DecidableEq ι]

def certificate (n : ℕ) (u : ι → σ → ℝ) : MvPolynomial ι ℝ :=
  gramTest (profiles n (fun e i => MvPolynomial.C (u e i)) MvPolynomial.X)

theorem eval_certificate (n : ℕ) (u : ι → σ → ℝ) (w : ι → ℝ) :
    MvPolynomial.eval w (certificate n u) = gramTest (profiles n u w) := by
  rw [certificate,map_gram,map_profiles]
  simp

theorem certified (n : ℕ) (u : ι → σ → ℝ) (w : ι → ℝ) :
    MvPolynomial.eval w (certificate n u) ≠ 0 ↔ PairRank (profiles n u w) := by
  rw [eval_certificate,gram_iff]

theorem Modes.certified (q : Modes u w b μ)
    (h : MvPolynomial.eval w (certificate n u) ≠ 0) : FourthRank (coordinates u b) :=
  q.rank ((Modal.certified n u w).mp h)

theorem Modes.witness (q : Modes u w b μ) (hs : Function.Injective μ)
    (hr : FourthRank (coordinates u b)) : MvPolynomial.eval w (certificate n u) ≠ 0 :=
  (Modal.certified n u w).mpr ((q.rank_simple hs).mpr hr)

theorem Modes.proper (q : Modes u w b μ) (hs : Function.Injective μ)
    (hr : FourthRank (coordinates u b)) : certificate n u ≠ 0 := by
  intro hz
  apply q.witness hs hr
  rw [hz,map_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem dense_poly {p : MvPolynomial ι ℝ} (hy : MvPolynomial.eval w p ≠ 0) :
    Dense {y | MvPolynomial.eval y p ≠ 0} := by
  intro x
  let a : ℝ → ι → ℝ := fun s e => x e + s*(w e-x e)
  let f : ι → Polynomial ℝ := fun e =>
    Polynomial.C (x e) + Polynomial.X * Polynomial.C (w e-x e)
  let g := MvPolynomial.eval₂Hom Polynomial.C f
  have h (t : ℝ) : (g p).eval t = MvPolynomial.eval (a t) p := by
    have e : (Polynomial.evalRingHom t).comp g = MvPolynomial.eval (a t) := by
      ext i <;> simp [g,a,f]
    exact DFunLike.congr_fun e p
  have hn : g p ≠ 0 := by
    intro hz
    have e := h 1
    simp [hz,a] at e
    exact hy e.symm
  have hr : ∀ᶠ s in (𝓝[≠] (0:ℝ)), a s ∈ {y | MvPolynomial.eval y p ≠ 0} := by
    refine Eventually.filter_mono (nhdsNE_le_cofinite _) ?_
    rw [eventually_cofinite]
    simp only [mem_setOf_eq,ne_eq,not_not,← h]
    exact Polynomial.finite_setOf_isRoot hn
  apply mem_closure_of_tendsto _ hr
  have ht : Continuous a := by unfold a; fun_prop
  have e : a 0 = x := by funext i; simp [a]
  exact e ▸ (ht.tendsto 0).mono_left nhdsWithin_le_nhds

omit [DecidableEq ι] in
theorem Modes.generic (q : Modes u w b μ) (hs : Function.Injective μ)
    (hr : FourthRank (coordinates u b)) : Dense {z | PairRank (profiles n u z)} := by
  classical
  simpa only [Modal.certified] using dense_poly (q.witness hs hr)

assert_kernel_only eval_certificate
assert_kernel_only certified
assert_kernel_only Modes.certified
assert_kernel_only Modes.witness
assert_kernel_only Modes.proper
assert_kernel_only dense_poly
assert_kernel_only Modes.generic
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
