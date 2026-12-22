import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityResponse

/-! # The last one-sided reading isolates a chosen edge without inverting the last row -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Stability

open Set Filter Asymptotics Endpoint Refocus Modal
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

open Transport

variable {R B m ε : ℝ} {Q : Type} [Fintype Q] {q : Q → Row P} {d : ℕ}

theorem last (r : Row P) (ht : 0 < h) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (J : ι → X →L[ℝ] Y) (n : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    ∃ A : ℝ, ∀ a b : System P J R, a.Bounded B → b.Bounded B →
      ∀ ε, 0 ≤ ε → (∀ j < n, ∀ i, |gap (a.atoms i) (b.atoms i) j| ≤ g*ε) →
      |b.report r h n - a.report r h n| ≤ ε →
      (∑ i, r.weight J n i * gap (a.atoms i) (b.atoms i) n) ≤ A*ε := by
  obtain ⟨K,hK,hk⟩ := r.bounded J h n (B*(1+R)^n)
  refine ⟨(1+K*g) / |r.scale h n|,?_⟩
  intro a b ha hb ε he lo obs
  have dd : |a.error b r h n| ≤ K*(g*ε) :=
    (hk _ _ (b.box_bound hR hB hb n) (a.box_bound hR hB ha n)).trans
      (mul_le_mul_of_nonneg_left (a.diff_bound b (mul_nonneg hg he) lo) hK)
  have s := (abs_sub (b.report r h n - a.report r h n) (a.error b r h n)).trans
    (add_le_add obs dd)
  rw [a.point b r ht n,add_sub_cancel_right] at s
  simp only [Row.matrix,mul_assoc,← Finset.mul_sum,abs_mul] at s
  have pos := abs_pos.mpr (r.nonzero ht n)
  apply (le_abs_self _).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ pos,mul_comm]
  exact s.trans (le_of_eq (by ring))

theorem one_cap (f : FullRank q J (d+1)) (ht : 0 < h) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hm : 0 < m) (i : ι) (r : Row P) (hi : 0 < r.weight J (d+1) i) :
    ∃ C : ℝ, ∀ a b : System P J R, a.Bounded B → b.Bounded B → ∀ ε, 0 ≤ ε →
      Observed q a b h (d+1) ε → |b.report r h (d+1) - a.report r h (d+1)| ≤ ε →
      ∀ ha : 0 < (a.atoms i).mass, ∀ hb : 0 < (b.atoms i).mass, m ≤ (b.atoms i).mass →
      (∀ j, 2*(a.nodes j).card ≤ d+1) →
      Wpow ((a.atoms i).unit ha) ((b.atoms i).unit hb) (d+1) ≤ C * ε := by
  obtain ⟨L,K,hl,hk,res⟩ := response f ht hR hB
  let g := gain L K (d+1)
  let k := ((1+R)^(d+1)-1)*g
  let w := r.weight J (d+1)
  obtain ⟨A,ha⟩ := last r ht hR hB J (d+1) (gain_pos hl hk (d+1))
  refine ⟨factor R m d * max g (max k ((A + (∑ j, w j)*k)/w i - k)),?_⟩
  intro a b h₁ h₂ ε he obs top hp hq me cap
  obtain ⟨s⟩ := res a b h₁ h₂ ε obs
  rw [mul_assoc]
  exact one_sided s hl hk he hR hm i hp hq me cap w (fun j => r.positive _ j) hi A
    (ha a b h₁ h₂ ε he (s.raw hl hk he) top)

assert_kernel_only last
assert_kernel_only one_cap
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
