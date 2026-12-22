import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefGermIdentity

/-!
# Global signed projections from one shared stationary report germ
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

variable {a j t : ℝ}


theorem SameGerm.uniform (he : SameGerm F G L M x)
    (hg : Complete G) (ag : AnalyticOnNhd ℝ G univ) (hx : ∀ t ∈ M, (hg.atTime t (x,0)).1 = x)
    (hp : ∀ t ∈ L, Reads F d t a) (ht : h ∈ M) : Reads G d h a := by
  let f := (innerSL ℝ d).comp (ContinuousLinearMap.snd ℝ X X) -
    a • (innerSL ℝ d).comp (ContinuousLinearMap.fst ℝ X X)
  intro q v m
  exact sub_eq_zero.mp (he.transfer hg ag hx f (f.analyticOnNhd _)
    (fun t ht q v m => sub_eq_zero.mpr (hp t ht q v m)) ht m)

theorem SameGerm.sign (he : SameGerm F G L M x)
    (hp : ∀ t ∈ L, Reads F d t 1 ∨ Reads F d t (-1))
    (hg : Complete G) (ag : AnalyticOnNhd ℝ G univ) (hx : ∀ t ∈ M, (hg.atTime t (x,0)).1 = x) (ht : h ∈ M) :
    Reads G d h 1 ∨ Reads G d h (-1) := by
  have hd : ContDiff ℝ 1 G := ag.contDiff
  let g := (innerSL ℝ d).comp (ContinuousLinearMap.fst ℝ X X)
  let f := g ∘ hg.atTime h
  have hf : Continuous f := g.continuous.comp (hg.at_continuous hd h)
  have hr (z : X × X) : ∃ w, g w = f z ∧ f w = g z := by
    refine ⟨Endpoint.rev (hg.atTime h z),rfl,?_⟩
    rw [show f = g ∘ hg.atTime h from rfl,Function.comp_apply,Census.reversible hg hd h]
    rfl
  let P (z : X × X) := ⟪d,z.2⟫_ℝ ^ 2 - ⟪d,z.1⟫_ℝ ^ 2
  have ap : AnalyticOnNhd ℝ P univ := fun z _ =>
    (((innerSL ℝ d).analyticAt _).comp analyticAt_snd).pow 2 |>.sub
      ((((innerSL ℝ d).analyticAt _).comp analyticAt_fst).pow 2)
  have ok (t : ℝ) (hl : t ∈ L) (p u : ℝ → X) (n : Motion F p u) : P (p 0,p t) = 0 := by
    rcases hp t hl with plus|minus
    · simp [P,plus p u n]
    · simp [P,minus p u n]
  have ha (z : X × X) : f z = g z ∨ f z = -g z := by
    have e := he.transfer hg ag hx P ap ok ht (hg.run z)
    rw [hg.start] at e
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp e)
  have run (q v : ℝ → X) (m : Motion G q v) :
      f (q 0,v 0) = ⟪d,q h⟫_ℝ := by
    unfold f
    rw [Function.comp_apply,Complete.atTime,hg.actual hd m]
    rfl
  rcases sign_rigidity g f hf hr ha with plus|minus
  · exact Or.inl fun q v m => by rw [one_mul,← run q v m,plus]; rfl
  · exact Or.inr fun q v m => by rw [neg_one_mul,← run q v m,minus]; rfl


assert_kernel_only SameGerm.uniform
assert_kernel_only SameGerm.sign

end TetraStereo.Engine.RingSaddle.Passage
end
