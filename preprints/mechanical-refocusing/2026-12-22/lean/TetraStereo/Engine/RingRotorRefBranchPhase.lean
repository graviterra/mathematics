import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefBranchModes

/-!
# Comparing full sampled phases on the six labelled sites

On the averaged coordinates both motions solve the same nonlinear
equation. Each of the other two vector coordinates solves an independent
oscillator equation. Matching half-turn signs suffice on each oscillator.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Bipartite

open scoped InnerProductSpace
open Census Real

variable {Y Z : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem project {F : Y → Y} {G : Z → Z} (D : Y →L[ℝ] Z)
    (he : ∀ x, D (F x) = G (D x)) {x v : ℝ → Y} (m : Motion F x v) :
    Motion G (D ∘ x) (D ∘ v) := by
  refine ⟨fun t => D.hasFDerivAt.comp_hasDerivAt t (m.position t),fun t => ?_⟩
  rw [Function.comp_apply,← he]
  exact D.hasFDerivAt.comp_hasDerivAt t (m.velocity t)

variable [FiniteDimensional ℝ Y] {p q : Weights} {a : Stretch}
  {t k σ τ : ℝ} {R : Positions Y →L[ℝ] Y}

theorem average_phase (a : Stretch) (h : p.k = q.k) (t : ℝ)
    (z : Positions Y × Positions Y) :
    average (((complete a p).atTime t z).1) = average (((complete a q).atTime t z).1) ∧
    average (((complete a p).atTime t z).2) = average (((complete a q).atTime t z).2) :=
  (project (G := field a q) (average (Y := Y)) (average_force a h)
    ((complete a p).run z)).unique (regular a q)
    (project (G := field a q) (average (Y := Y)) (average_force a (p := q) rfl)
      ((complete a q).run z))
    (by simp [Complete.start]) (by simp [Complete.start]) t

def Signed (a : Stretch) (p : Weights) (R : Positions Y →L[ℝ] Y) (t σ : ℝ) : Prop :=
  ∀ z, R (((complete a p).atTime t z).1) = σ • R z.1 ∧
    R (((complete a p).atTime t z).2) = σ • R z.2

theorem signed (hk : k ≠ 0) (hs : sin (k*t) = 0) (hc : cos (k*t) = σ)
    (hf : ∀ x, R (field a p x) = (-(k^2)) • R x) : Signed a p R t σ := by
  intro z
  have h (y : Y) :
      ⟪y,R (((complete a p).atTime t z).1)⟫_ℝ = ⟪y,σ • R z.1⟫_ℝ ∧
      ⟪y,R (((complete a p).atTime t z).2)⟫_ℝ = ⟪y,σ • R z.2⟫_ℝ := by
    let D := (innerSL ℝ y).comp R
    have he (x : Positions Y) : D (field a p x) = Spring.force k (D x) := by
      simp [D,hf,Spring.force,real_inner_smul_right]
    have m := (project D he ((complete a p).run z)).unique (Spring.smooth k)
      (Spring.motion hk (D z.1) (D z.2))
      (by simp [Complete.start,Spring.position]) (by simp [Complete.start,Spring.velocity]) t
    simpa only [Complete.atTime,Function.comp_apply,D,ContinuousLinearMap.comp_apply,
      innerSL_apply_apply,Spring.position,Spring.velocity,hs,hc,mul_zero,add_zero,zero_add,
      real_inner_smul_right,mul_comm σ] using m
  exact ⟨ext_inner_left ℝ (fun y => (h y).1),ext_inner_left ℝ (fun y => (h y).2)⟩

theorem phase (h : p.k = q.k)
    (hp : Signed (Y := Y) a p plus t σ) (hm : Signed (Y := Y) a p minus t τ)
    (gp : Signed (Y := Y) a q plus t σ) (gm : Signed (Y := Y) a q minus t τ) :
    (complete (Y := Y) a p).atTime t = (complete a q).atTime t := by
  funext z
  obtain ⟨x,v⟩ := average_phase a h t z
  exact Prod.ext
    (coordinates x ((hp z).1.trans (gp z).1.symm) ((hm z).1.trans (gm z).1.symm))
    (coordinates v ((hp z).2.trans (gp z).2.symm) ((hm z).2.trans (gm z).2.symm))

assert_kernel_only project
assert_kernel_only average_phase
assert_kernel_only signed
assert_kernel_only phase

end TetraStereo.Engine.RingSaddle.Passage.Bipartite
end
