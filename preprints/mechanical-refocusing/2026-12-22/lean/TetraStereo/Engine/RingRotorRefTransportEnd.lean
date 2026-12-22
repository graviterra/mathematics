import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefTransportStable

/-! # Quantitative stability for both finite response schemes -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Transport

open MeasureTheory intervalIntegral

variable {R ε L K m : ℝ} {ι Q : Type} [Fintype ι] [Fintype Q] {d : ℕ}
    {a b : ι → Atoms R}

theorem two_sided (r : Response a b (d+2) L K ε Q)
    (hl : 0 ≤ L) (hk : 0 ≤ K) (he : 0 ≤ ε) (hR : 0 ≤ R)
    (hm : 0 < m) (i : ι) (hu : 0 < (a i).mass) (hv : 0 < (b i).mass)
    (h₁ : m ≤ (b i).mass) (cap : (a i).s.card + (b i).s.card ≤ d+2) :
    Wpow ((a i).unit hu) ((b i).unit hv) (d+1) ≤
      factor R m d * (gain L K (d+2) * ε) :=
  normalize_transport _ _ hu hv hm h₁ (mul_nonneg (gain_pos hl hk _) he) hR d
    (Or.inr cap) fun j hj => r.raw hl hk he j (by omega) i

/-- Only a single positive diagonal row through the chosen edge is needed
after the lower-order rows have been inverted. -/
theorem one_sided (r : Response a b (d+1) L K ε Q)
    (hl : 0 ≤ L) (hk : 0 ≤ K) (he : 0 ≤ ε) (hR : 0 ≤ R)
    (hm : 0 < m) (i : ι) (hu : 0 < (a i).mass) (hv : 0 < (b i).mass)
    (h₁ : m ≤ (b i).mass) (cap : ∀ j, 2*(a j).s.card ≤ d+1)
    (w : ι → ℝ) (hw : ∀ j, 0 ≤ w j) (hi : 0 < w i)
    (A : ℝ) (obs : ∑ j, w j * gap (a j) (b j) (d+1) ≤ A*ε) :
    let g := gain L K (d+1)
    let k := ((1+R)^(d+1)-1)*g
    let C := max g (max k ((A + (∑ j, w j)*k)/w i - k))
    Wpow ((a i).unit hu) ((b i).unit hv) (d+1) ≤ factor R m d * (C * ε) := by
  intro g k C
  have hg : 0 ≤ g := gain_pos hl hk _
  have hC : g ≤ C := le_max_left _ _
  apply normalize_transport _ _ hu hv hm h₁ (mul_nonneg (hg.trans hC) he) hR d (Or.inl (cap i))
  intro j hj
  rcases hj.eq_or_lt with e | e
  · subst j
    have lo (j : ι) : -(k*ε) ≤ gap (a j) (b j) (d+1) := by
      unfold k
      rw [mul_assoc]
      exact cone _ _ hR (mul_nonneg hg he) _ (cap j) (fun l h => r.raw hl hk he l h j)
    have h := isolate (fun j => gap (a j) (b j) (d+1)) w i (k*ε) (A*ε) lo hw hi obs
    apply h.trans
    unfold C
    rw [max_mul_of_nonneg _ _ he,max_mul_of_nonneg _ _ he]
    apply le_trans _ (le_max_right _ _)
    apply le_of_eq
    congr 1
    ring
  · exact (r.raw hl hk he j e i).trans (mul_le_mul_of_nonneg_right hC he)

assert_kernel_only two_sided
assert_kernel_only one_sided
end TetraStereo.Engine.RingSaddle.Passage.Transport
end
