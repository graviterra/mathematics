import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateResponse

/-! # Transport estimates from mixed lower rows and one final diagonal -/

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
variable {R B m ε : ℝ} {p : ℕ}
open Transport

def diagonal (ax : Axes J P v w d y) (wave : Waves w S C) (a : κ) : Row P :=
  ⟨v a,v a,w a,w a,ax.mode a,ax.mode a,S a,C a,S a,C a,wave.flow a,wave.start a,
    wave.velocity a,wave.flow a,wave.start a,wave.velocity a⟩

theorem pure (ax : Axes J P v w d y) (wave : Waves w S C)
    (A : Stability.System P J R) (a : κ) (h : ℝ) (j : ℕ) :
    report A v S C h j (a,a,a) = A.report (diagonal ax wave a) h j := by
  simp only [report,reading,mixed,step,if_true,extract,iteratedDeriv_zero,Nat.factorial_zero,
    Nat.cast_one,div_one,zero_smul,add_zero]
  rfl

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem visible (ax : Axes J P v w d y) (wave : Waves w S C) (i : ι) (j : ℕ) :
    ∃ a, 0 < (diagonal ax wave a).weight J j i := by
  obtain ⟨a,h⟩ := live ax.rank i
  have p : J i (v a) ≠ 0 := by
    rw [ax.edge]
    have hy : y i ≠ 0 := by intro z; simpa [z] using ax.unit i
    exact smul_ne_zero h hy
  exact ⟨a,(diagonal ax wave a).strict j i p p⟩

variable [Fintype κ]

theorem two_caps (ax : Axes J P v w d y) (wave : Waves w S C)
    (ht : 0 < h) (hR : 0 ≤ R) (hB : 0 ≤ B) (hm : 0 < m) (p : ℕ) :
    ∃ K : ℝ, ∀ a b : Stability.System P J R, a.Bounded B → b.Bounded B → ∀ ε, 0 ≤ ε →
      Observed a b v S C h (p+2) ε → ∀ i, ∀ ha : 0 < (a.atoms i).mass,
      ∀ hb : 0 < (b.atoms i).mass, m ≤ (b.atoms i).mass →
      (a.nodes i).card + (b.nodes i).card ≤ p+2 →
      Wpow ((a.atoms i).unit ha) ((b.atoms i).unit hb) (p+1) ≤ K * ε := by
  obtain ⟨L,K,hl,hk,r⟩ := response ax wave ht hR hB (p+2)
  refine ⟨Transport.factor R m p * gain L K (p+2),?_⟩
  intro a b ha hb ε he obs i hp hq me cap
  obtain ⟨s⟩ := r a b ha hb ε obs
  rw [mul_assoc]
  exact two_sided s hl hk he hR hm i hp hq me cap

theorem one_cap (ax : Axes J P v w d y) (wave : Waves w S C)
    (ht : 0 < h) (hR : 0 ≤ R) (hB : 0 ≤ B) (hm : 0 < m) (i : ι) (p : ℕ) :
    ∃ K : ℝ, ∀ a b : Stability.System P J R, a.Bounded B → b.Bounded B → ∀ ε, 0 ≤ ε →
      Observed a b v S C h (p+1) ε →
      (∀ t, |report b v S C h (p+1) (t,t,t) - report a v S C h (p+1) (t,t,t)| ≤ ε) →
      ∀ ha : 0 < (a.atoms i).mass, ∀ hb : 0 < (b.atoms i).mass, m ≤ (b.atoms i).mass →
      (∀ j, 2*(a.nodes j).card ≤ p+1) →
      Wpow ((a.atoms i).unit ha) ((b.atoms i).unit hb) (p+1) ≤ K * ε := by
  obtain ⟨L,K,hl,hk,res⟩ := response ax wave ht hR hB (p+1)
  obtain ⟨t,hi⟩ := visible ax wave i (p+1)
  let r := diagonal ax wave t
  let g := gain L K (p+1)
  let k := ((1+R)^(p+1)-1)*g
  let z := r.weight J (p+1)
  obtain ⟨A,ha⟩ := Stability.last r ht hR hB J (p+1) (gain_pos hl hk (p+1))
  refine ⟨Transport.factor R m p * max g (max k ((A + (∑ j, z j)*k)/z i - k)),?_⟩
  intro a b h₁ h₂ ε he obs top hp hq me cap
  obtain ⟨s⟩ := res a b h₁ h₂ ε obs
  have long := top t
  rw [pure ax wave,pure ax wave] at long
  rw [mul_assoc]
  exact one_sided s hl hk he hR hm i hp hq me cap z (fun j => r.positive _ j) hi A
    (ha a b h₁ h₂ ε he (s.raw hl hk he) long)

assert_kernel_only pure
assert_kernel_only visible
assert_kernel_only two_caps
assert_kernel_only one_cap
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
