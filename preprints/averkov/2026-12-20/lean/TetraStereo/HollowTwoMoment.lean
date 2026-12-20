import TetraStereo.HollowBerwald
import TetraStereo.HollowTwo

/-! Connect the integrated cap estimate directly to the two-dimensional
kernel calculation. The first moment and geometric bounds are inputs.
The second moment comparison is a conclusion of the cap geometry. -/
open MeasureTheory Set
namespace Hollow.Two
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  {h : E → ℝ} {H B W I G C V : ℝ} {n : ℕ}

theorem from_caps (hw : 0 < B) (hp : 0 < H) (hm : Measurable h)
    (bb : ∀ᵐ x ∂μ, h x ∈ Icc 0 H) (bm : Facet.CapChord n B H μ h)
    (mass : W = (n.factorial : ℝ) * B)
    (first : I = ((n+1).factorial : ℝ) * ∫ x, h x ∂μ) (hi : 0 < I) (gp : 0 < G)
    (plane : 2*C ≤ (W+1)^2/W) (cone : I ≤ W^2) (lift : I ≤ G^2)
    (fib : V ≤ 2*C*(((n+2).factorial : ℝ) / 2 * ∫ x, h x^2 ∂μ)) :
    V ≤ (G*(G+1))^2 ∧
    (V = (G*(G+1))^2 → W = G ∧ 2*C = (W+1)^2/W ∧ I = W^2 ∧
      ((n+2).factorial : ℝ) / 2 * (∫ x, h x^2 ∂μ) = W^3) := by
  let J := ((n+2).factorial : ℝ) / 2 * ∫ x, h x^2 ∂μ
  have nn : 0 ≤ J := mul_nonneg (by positivity) (integral_nonneg (fun x => sq_nonneg _))
  have ber : W*J ≤ I^2 := by
    have b := Facet.factorial_comparison hw hp hm bb bm mass first hi 1
    have fac : (Nat.factorial (1+1) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [pow_one,fac] at b
    exact b
  have cert : Bounds W G C I J V := ⟨by rw [mass]; positivity,
    gp,hi.le,nn,plane,cone,lift,ber,fib⟩
  refine ⟨cert.bound,fun eq => ?_⟩
  obtain ⟨a,b,c,d,_⟩ := cert.rigid eq
  exact ⟨a,b,c,d⟩

end Hollow.Two
assert_kernel_only Hollow.Two.from_caps
#print axioms Hollow.Two.from_caps
