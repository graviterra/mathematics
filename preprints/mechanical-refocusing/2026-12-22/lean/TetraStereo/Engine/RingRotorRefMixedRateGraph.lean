import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMixedRateCaps

/-! # E7 on a graph under a single fourth-degree modal rank test -/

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

variable [Fintype κ]

/-- Rival and reference both have at most r scales. Only the coefficients
x_a^(2j) x_c^2 of the paired differential are required at index j. -/
theorem E7_two (ax : Axes J P v w d y) (wave : Waves w S C)
    (hr : 1 ≤ r) (ht : 0 < h) (hR : 0 ≤ R) (hB : 0 ≤ B) (hm : 0 < m) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : Stability.System P J R, a.Bounded B → b.Bounded B → ∀ ε, 0 ≤ ε →
      Observed a b v S C h (2*r) ε → ∀ i, ∀ ha : 0 < (a.atoms i).mass,
      ∀ hb : 0 < (b.atoms i).mass, m ≤ (b.atoms i).mass →
      (a.nodes i).card ≤ r → (b.nodes i).card ≤ r →
      W ((a.atoms i).unit ha) ((b.atoms i).unit hb) (2*r-1) ≤
        K * ε^(1/((2*r-1:ℕ):ℝ)) := by
  let p := 2*r-2
  have e : p+2 = 2*r := by unfold p; omega
  obtain ⟨A,bound⟩ := two_caps ax wave ht hR hB hm p
  refine ⟨(max 1 A)^(1/((2*r-1:ℕ):ℝ)),by positivity,?_⟩
  intro a b ah bh ε he obs i ha hb hmb c₁ c₂
  apply Stability.root he
  rw [show 2*r-1 = p+1 by omega]
  exact bound a b ah bh ε he (by rwa [e]) i ha hb hmb (by omega)

/-- Only the reference has a scale cap. The last measurements are diagonal
mode pairs. The rival may carry an arbitrary finite collection on each edge. -/
theorem E7_one (ax : Axes J P v w d y) (wave : Waves w S C)
    (hr : 1 ≤ r) (ht : 0 < h) (hR : 0 ≤ R) (hB : 0 ≤ B) (hm : 0 < m) (i : ι) :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : Stability.System P J R, a.Bounded B → b.Bounded B → ∀ ε, 0 ≤ ε →
      Observed a b v S C h (2*r) ε →
      (∀ t, |report b v S C h (2*r) (t,t,t) - report a v S C h (2*r) (t,t,t)| ≤ ε) →
      ∀ ha : 0 < (a.atoms i).mass, ∀ hb : 0 < (b.atoms i).mass, m ≤ (b.atoms i).mass →
      (∀ j, (a.nodes j).card ≤ r) →
      W ((a.atoms i).unit ha) ((b.atoms i).unit hb) (2*r) ≤
        K * ε^(1/((2*r:ℕ):ℝ)) := by
  let p := 2*r-1
  have e : p+1 = 2*r := by unfold p; omega
  obtain ⟨A,bound⟩ := one_cap ax wave ht hR hB hm i p
  refine ⟨(max 1 A)^(1/((2*r:ℕ):ℝ)),by positivity,?_⟩
  intro a b ah bh ε he obs extra ha hb hmb c
  apply Stability.root he
  rw [← e]
  exact bound a b ah bh ε he (by rwa [e]) (by rwa [e]) ha hb hmb
    (fun j => by rw [e]; exact Nat.mul_le_mul_left _ (c j))

assert_kernel_only E7_two
assert_kernel_only E7_one
end TetraStereo.Engine.RingSaddle.Passage.Multi.MixedRate
end
