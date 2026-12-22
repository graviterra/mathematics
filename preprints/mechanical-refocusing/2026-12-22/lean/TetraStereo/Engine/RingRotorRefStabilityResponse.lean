import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefStabilityBounds
import TetraStereo.Engine.RingRotorRefStabilityRank

/-! # From mechanical measurements to the triangular response theorem -/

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

def Observed (q : Q → Row P) (a b : System P J R) (h : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ j < n, ∀ t, |b.report (q t) h j - a.report (q t) h j| ≤ ε

theorem response (f : FullRank q J n) (ht : 0 < h) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧
      ∀ a b : System P J R, a.Bounded B → b.Bounded B → ∀ ε,
        Observed q a b h n ε → Nonempty (Response a.atoms b.atoms n L K ε Q) := by
  obtain ⟨C,L,hl,inv,cb⟩ := f.inverse ht
  obtain ⟨K,hk,bd⟩ := bounds q J hR hB h n
  refine ⟨L,K,hl,hk,?_⟩
  intro a b ha hb ε hε
  refine ⟨⟨fun j t => (q t).matrix J h j,C,fun j t => a.error b (q t) h j,?_,
    bd a b ha hb,inv,cb⟩⟩
  intro j hj t
  rw [← a.point b (q t) ht j]
  exact hε j hj t

theorem two_caps (f : FullRank q J (d+2)) (ht : 0 < h) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hm : 0 < m) :
    ∃ C : ℝ, ∀ a b : System P J R, a.Bounded B → b.Bounded B → ∀ ε, 0 ≤ ε →
      Observed q a b h (d+2) ε → ∀ i, ∀ ha : 0 < (a.atoms i).mass,
      ∀ hb : 0 < (b.atoms i).mass, m ≤ (b.atoms i).mass →
      (a.nodes i).card + (b.nodes i).card ≤ d+2 →
      Wpow ((a.atoms i).unit ha) ((b.atoms i).unit hb) (d+1) ≤ C * ε := by
  obtain ⟨L,K,hl,hk,r⟩ := response f ht hR hB
  refine ⟨factor R m d * gain L K (d+2),?_⟩
  intro a b ha hb ε he obs i hp hq me cap
  obtain ⟨s⟩ := r a b ha hb ε obs
  rw [mul_assoc]
  exact two_sided s hl hk he hR hm i hp hq me cap

assert_kernel_only response
assert_kernel_only two_caps
end TetraStereo.Engine.RingSaddle.Passage.Multi.Stability
end
