import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefCloud
import TetraStereo.Engine.RingRotorRefModePhase

/-!
# At most two joint phase patterns regardless of dimension or number of sampled times
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter
open scoped Topology

open scoped InnerProductSpace
open Endpoint
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {F G : X → X} {U V : X → ℝ} {L M : Set ℝ} {h B C : ℝ}
  {x y p d : X} {z : X × X} {R : X → X → Prop} {D : Set X} {n : ℕ}
  {A : X →L[ℝ] X} {f : X → X}

open Refocus
variable {T H : X →L[ℝ] X} {b σ K k : ℝ} {q v w u : ℝ → X}


omit [FiniteDimensional ℝ X] in
/-- An odd half-period for one frequency synchronizes the signs of
*all* common resonances, including those with unrelated eigenvalues. -/
theorem parity_link {t j : ℝ} (hc : Complete F) (ax : Axis F d j)
    (hs : Real.sin (j*h) = 0) (ht : Real.sin (j*t) = 0)
    (hk : 0 < k) (hu : Real.sin (k*h) = 0) (hf : Real.cos (k*h) = -1)
    (hv : Real.sin (k*t) = 0) :
    Real.cos (j*h) = 1 ∧ Real.cos (j*t) = 1 ∨
      Real.cos (j*t) = Real.cos (k*t) ∧ Real.cos (j*h) = -1 := by
  obtain ⟨n,hn⟩ := Real.sin_eq_zero_iff.mp hv
  have a := Real.sin_eq_zero_iff_cos_eq.mp hs
  have b := Real.sin_eq_zero_iff_cos_eq.mp ht
  have hp : Reads F d t 1 ∨ Reads F d t (-1) := by
    have e := ax.reads ht
    rcases b with p|p
    · exact Or.inl (p ▸ e)
    · exact Or.inr (p ▸ e)
  have v := (ax.reads hs).cross hc ax.unit a hp hk hu hf hn
  have e := (ax.reads ht).unique hc ax.unit v
  rcases a with p|p
  · left
    exact ⟨p,by rwa [p,one_zpow] at e⟩
  · right
    exact ⟨by rwa [p,← Real.cos_int_mul_pi,hn] at e,p⟩

/-- Either the identity occurs on every mode, or every sign is
the one at a single representative lag chosen before the launch. -/
theorem two_patterns (r : Split F U A T) (hl : h ∈ L) :
    ∃ u ∈ L, ∀ t ∈ L,
      (∀ d k, Resonance A T L d k → Real.cos (k*t) = 1) ∨
      (∀ d k, Resonance A T L d k → Real.cos (k*t) = Real.cos (k*u)) := by
  by_cases hn : ∃ d k, Resonance A T L d k ∧ ∃ u ∈ L, Real.cos (k*u) = -1
  · obtain ⟨d,k,m,u,hu,hf⟩ := hn
    refine ⟨u,hu,fun t ht => ?_⟩
    have hs (b : X) (j : ℝ) (a : Resonance A T L b j) :=
      parity_link r.complete (r.axis _ _ a) (a.times u hu) (a.times t ht)
        m.positive (m.times u hu) hf (m.times t ht)
    rcases Real.sin_eq_zero_iff_cos_eq.mp (m.times t ht) with h₁|h₂
    · exact Or.inl fun b j a => (hs b j a).elim And.right (fun e => e.1.trans h₁)
    · exact Or.inr fun b j a => (hs b j a).elim (fun e => e.2.trans e.1.symm)
        (fun e => (e.1.trans h₂).trans e.2.symm)
  · exact ⟨h,hl,fun t ht => Or.inl fun d k a =>
      (Real.sin_eq_zero_iff_cos_eq.mp (a.times t ht)).resolve_right
        fun e => hn ⟨d,k,a,t,ht,e⟩⟩

assert_kernel_only parity_link
assert_kernel_only two_patterns

end TetraStereo.Engine.RingSaddle.Passage
end
