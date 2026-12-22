import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateResonance

/-! # Graph rates from ordinary coefficients at a prescribed return -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate

open Set Filter Asymptotics Endpoint Refocus Modal Stability
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}


variable {κ : Type} {v : κ → X} {w : κ → ℝ} {d : κ → ι → ℝ}
    {y : ι → Y} {S C : κ → ℝ → ℝ} {F G : X → X} {j l : ℕ}

variable {σ : Type} [Fintype σ] {u : ι → σ → ℝ} {g : ι → ℝ}
    {D : (σ → ℝ) →ₗ[ℝ] X} {R B m ε : ℝ}
open Transport

/-- Ordinary bivariate coefficients, with a single velocity derivative and
no position component in the differentiated direction. -/
def velocityReport (a : Stability.System P J R) (v : κ → X) (h : ℝ)
    (j : ℕ) (q : Test κ) :=
  let c := (splitField a.nodes a.bonds a.base a.symm).complete
  let l := step q.1 q.2.1
  extract (2*(j+1)-l) (fun t => extract l (fun z =>
    surface c h (v q.1) (v q.2.1) (v q.2.2) (0,-v q.2.2) (t,z)))

theorem velocityReport_eq (a : Stability.System P J R)
    (hs : ∀ i, S i h = 0 ∧ C i h = 1) (v : κ → X) (j : ℕ) (q : Test κ) :
    report a v S C h j q = velocityReport a v h j q := by
  have af : AnalyticOnNhd ℝ (field a.nodes a.bonds a.base) univ :=
    mixed_analytic (Finset.univ.sigma a.nodes) (fun p => a.bonds p.1 p.2) a.base
  have hl : step q.1 q.2.1 ≤ 2*(j+1) := by unfold step; split <;> omega
  simp only [report,reading,impulse,(hs q.2.2).1,(hs q.2.2).2,zero_smul,neg_smul,one_smul]
  exact ordinary af _ _ _ _ _ _ hl

def VelocityObserved (a b : Stability.System P J R) (v : κ → X) (h : ℝ)
    (n : ℕ) (ε : ℝ) : Prop :=
  ∀ j < n, ∀ q, |velocityReport b v h j q - velocityReport a v h j q| ≤ ε

def Rates (P : X →L[ℝ] X) (J : ι → X →L[ℝ] Y) (v : κ → X) (h : ℝ) : Prop :=
  ∀ (r : ℕ) (R B m : ℝ), 1 ≤ r → 0 ≤ R → 0 ≤ B → 0 < m → ∀ i : ι,
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧
      ∀ a b : Stability.System P J R, a.Bounded B → b.Bounded B → ∀ ε, 0 ≤ ε →
      VelocityObserved a b v h (2*r) ε →
      ∀ ha : 0 < (a.atoms i).mass, ∀ hb : 0 < (b.atoms i).mass, m ≤ (b.atoms i).mass →
      ((a.nodes i).card ≤ r → (b.nodes i).card ≤ r →
        W ((a.atoms i).unit ha) ((b.atoms i).unit hb) (2*r-1) ≤
          K * ε^(1/((2*r-1:ℕ):ℝ))) ∧
      ((∀ j, (a.nodes j).card ≤ r) →
        (∀ t, |velocityReport b v h (2*r) (t,t,t) - velocityReport a v h (2*r) (t,t,t)| ≤ ε) →
        W ((a.atoms i).unit ha) ((b.atoms i).unit hb) (2*r) ≤
          L * ε^(1/((2*r:ℕ):ℝ)))

theorem resonant_rates (fr : Frame J u D y) (ρ : Resonance u g h) (ht : 0 < h) :
    Rates (linearBonds J g) J (launch D ρ) h := by
  classical
  obtain ⟨S,C,w,d,ax,wave,hs⟩ := resonant_waves fr ρ ht
  intro r R B m hr hR hB hm i
  obtain ⟨K,hK,two⟩ := E7_two ax wave hr ht hR hB hm
  obtain ⟨L,hL,one⟩ := E7_one ax wave hr ht hR hB hm i
  refine ⟨K,L,hK,hL,?_⟩
  intro a b ah bh ε he obs ha hb hmb
  have o : Observed a b (launch D ρ) S C h (2*r) ε := by
    intro j hj q
    rw [velocityReport_eq _ hs,velocityReport_eq _ hs]
    exact obs j hj q
  refine ⟨two a b ah bh ε he o i ha hb hmb,fun cap extra =>
    one a b ah bh ε he o ?_ ha hb hmb cap⟩
  intro t
  rw [velocityReport_eq _ hs,velocityReport_eq _ hs]
  exact extra t

assert_kernel_only velocityReport_eq
assert_kernel_only resonant_rates
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
