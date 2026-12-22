import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefOrderAxis
import TetraStereo.Engine.RingRotorRefRadial

/-!
# The last odd coefficient tested on visible axes

After confining the lower coefficients to the invisible subspace, the
position jet still tests a radial scalar at the top odd degree.  Equality
of the two linearizations on the visible subspace follows from symmetry.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set
open scoped InnerProductSpace
open Endpoint Refocus

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L : Set ℝ} {h : ℝ}
  {A T P H S : X →L[ℝ] X} {N : ℝ → X → X} {m : ℕ} {D : ℕ → ℝ → X → X}

theorem Cubic.order_radial (c : Cubic F P A T N)
    (r : Split F U A T) (g : Split G V H S)
    (af : AnalyticOnNhd ℝ F univ) (ag : AnalyticOnNhd ℝ G univ)
    (hg₀ : G 0 = 0) (ho : ∀ x, F (-x) = -F x)
    (hl : h ∈ L) (hn : h ≠ 0)
    (hj : ∀ t ∈ L, SamePositionsOrder m (posMap r.complete |t|) (posMap g.complete |t|))
    (hd : ∀ i, ContDiff ℝ 1 (Function.uncurry (D i)))
    (he : ∀ s x, F (s • x) - G (s • x) = s • D 0 s x)
    (hs : ∀ i s x, D i s x = D i 0 x + s^2 • D (i+1) s x)
    (i : ℕ) (hp : 0 < i) (hi : 2*i ≤ m+2)
    (z : X) (w : ℝ) (ef : P z = w • z) (hz : z ∈ (quiet A T L)ᗮ) :
    ⟪z,D i 0 z⟫_ℝ = 0 := by
  have lin := c.order_terms r af g.complete ag g.work hg₀ ho hl hn hj hd he hs 0 (by omega)
  have rem := c.order_remainder r af g.complete ag g.work hg₀ ho hl hn hj hd he hs i hi
  have same := order_linear_orthogonal r.work g.work r.regular g.regular hd he lin z hz
  have zf : fderiv ℝ F 0 z = w • z := by rw [c.derivative r.regular, ef]
  exact r.radial_zero g af ag c.still hg₀ hl hn (m := 2*i) (even_two_mul i)
    (by omega) (hd i) rem (order_homogeneous hd he hs i)
    (fun j hj' => (hj h hl).2.1 j (hj'.trans hi)) z w zf (same.symm.trans zf) hz

assert_kernel_only Cubic.order_radial

end TetraStereo.Engine.RingSaddle.Passage
end
