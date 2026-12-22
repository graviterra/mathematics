import TetraStereo.KernelOnly
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Recovering a reversible symplectic phase map from its position endpoint

Work in mass-scaled coordinates. The observation is the position as a function
of the entire launch, at one fixed lag. Two reversible symplectic maps with
the same endpoint differ by a position-dependent momentum translation.
Preservation of their respective mechanical energies forces that translation
to vanish. For time maps we then identify the part of the force difference
that could lie in the kernel of the endpoint's velocity derivative.

Symplecticity, reversibility and energy conservation are hypotheses here.
No integration scheme or solution of an initial value problem is assumed to
satisfy them automatically.
-/

set_option autoImplicit false
noncomputable section

open scoped InnerProductSpace

namespace TetraStereo.Engine.RingSaddle.Endpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Canonical alternating form on position and momentum increments. -/
def omega (u v : E × E) : ℝ := ⟪u.1, v.2⟫_ℝ - ⟪v.1, u.2⟫_ℝ

structure Symplectic (S : E × E → E × E) : Prop where
  diff : Differentiable ℝ S
  form : ∀ z u v, omega (fderiv ℝ S z u) (fderiv ℝ S z v) = omega u v

def rev (z : E × E) : E × E := (z.1, -z.2)

def Reversible (S : E × E → E × E) : Prop := ∀ z, S (rev (S z)) = rev z

def Conserves (S : E × E → E × E) (U : E → ℝ) : Prop :=
  ∀ z, ‖(S z).2‖ ^ 2 / 2 + U (S z).1 = ‖z.2‖ ^ 2 / 2 + U z.1

def kick (k : E → E) (z : E × E) : E × E := (z.1, z.2 + k z.1)

variable {S T : E × E → E × E} {U V : E → ℝ}

omit [InnerProductSpace ℝ E] in
theorem rev_rev (z : E × E) : rev (rev z) = z := by simp [rev]

omit [InnerProductSpace ℝ E] in
theorem Reversible.onto (h : Reversible S) : Function.Surjective S :=
  fun y => ⟨rev (S (rev y)), (h _).trans (rev_rev y)⟩

theorem Symplectic.comp (hT : Symplectic T) (hS : Symplectic S) :
    Symplectic (T ∘ S) := by
  refine ⟨hT.diff.comp hS.diff, fun z u v => ?_⟩
  rw [fderiv_comp z (hT.diff _) (hS.diff _)]
  exact (hT.form _ _ _).trans (hS.form _ u v)

theorem Symplectic.inverse (hS : Symplectic S) (hr : Reversible S) :
    Symplectic (rev ∘ S ∘ rev) := by
  have hd : Differentiable ℝ (rev : E × E → E × E) := by unfold rev; fun_prop
  have hi := hd.comp (hS.diff.comp hd)
  refine ⟨hi, fun z u v => ?_⟩
  have he : S ∘ (rev ∘ S ∘ rev) = id := funext fun x => (hr _).trans (rev_rev x)
  have hm := fderiv_comp z (hS.diff _) (hi z)
  rw [he, fderiv_id] at hm
  rw [← hS.form ((rev ∘ S ∘ rev) z), ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply, ← hm]
  rfl

/-- A symplectic map covering the identity acts by translation on each fibre. -/
theorem Symplectic.translation (hS : Symplectic S) (hq : ∀ z, (S z).1 = z.1) :
    ∃ k : E → E, S = kick k := by
  have hfst (z u : E × E) : (fderiv ℝ S z u).1 = u.1 := by
    have hd := (hS.diff z).hasFDerivAt.fst
    rw [show (fun x => (S x).1) = Prod.fst from funext hq] at hd
    exact DFunLike.congr_fun (hd.unique hasFDerivAt_fst) u
  have hsnd (z : E × E) (p : E) : (fderiv ℝ S z (0, p)).2 = p := by
    apply ext_inner_left ℝ
    intro q
    simpa only [omega, hfst, inner_zero_left, sub_zero] using hS.form z (q, 0) (0, p)
  refine ⟨fun q => (S (q, 0)).2, ?_⟩
  funext ⟨q, p⟩
  refine Prod.ext (hq _) ?_
  let f := fun p : E => (S (q, p)).2 - p
  have zero (y : E) : HasFDerivAt f (0 : E →L[ℝ] E) y := by
    have hy := (((hS.diff (q, y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right q y)).snd).sub (hasFDerivAt_id y)
    convert hy using 1
    ext v
    change (0 : E) = (fderiv ℝ S (q, y) (0, v)).2 - v
    rw [hsnd, sub_self]
  have hc := is_const_of_fderiv_eq_zero (fun x => (zero x).differentiableAt)
    (fun x => (zero x).fderiv) p 0
  change (S (q, p)).2 = p + (S (q, 0)).2
  simpa only [f, sub_zero, sub_eq_iff_eq_add, add_comm] using hc

/-- The unobserved relative transformation has no linear or nonlinear
dependence on the incoming momentum. -/
theorem endpoint_kick (hS : Symplectic S) (hT : Symplectic T) (hr : Reversible S)
    (hq : ∀ z, (S z).1 = (T z).1) : ∃ k : E → E, ∀ z, T z = kick k (S z) := by
  have hk := hT.comp (hS.inverse hr)
  obtain ⟨k, hk⟩ := hk.translation (fun z => by
    change (T (rev (S (rev z)))).1 = z.1
    rw [← hq, hr, rev_rev])
  refine ⟨k, fun z => ?_⟩
  have he := congrFun hk (S z)
  simpa only [Function.comp_apply, hr z, rev_rev] using he

omit [InnerProductSpace ℝ E] in
theorem kick_commutes (hr : Reversible S) (ht : Reversible T) {k : E → E}
    (hk : ∀ z, T z = kick k (S z)) : ∀ z, S (kick k z) = kick k (S z) := by
  have rel (y : E × E) : kick k (S (rev (kick k y))) = S (rev y) := by
    obtain ⟨x, rfl⟩ := hr.onto y
    rw [← hk x, ← hk, ht, hr]
  intro z
  have hrev : rev (kick k (rev (kick k z))) = z := by simp [rev, kick]
  have h := rel (rev (kick k z))
  rw [hrev, rev_rev] at h
  exact h.symm

private def gain (k : E → E) (z : E × E) : ℝ := ‖(kick k z).2‖ ^ 2 - ‖z.2‖ ^ 2

omit [InnerProductSpace ℝ E] in
private theorem gain_unchanged (he : Conserves S U) {k : E → E}
    (hc : ∀ z, S (kick k z) = kick k (S z)) (z : E × E) : gain k (S z) = gain k z := by
  have h := he (kick k z)
  rw [hc] at h
  simp only [gain, kick] at h ⊢
  linarith only [h, he z]

/-- The quadratic kinetic energy has a strictly positive second difference
along every nonzero momentum translation. -/
theorem phase_of_endpoint (hS : Symplectic S) (hT : Symplectic T)
    (hr : Reversible S) (ht : Reversible T) (he : Conserves S U) (hf : Conserves T V)
    (hq : ∀ z, (S z).1 = (T z).1) : S = T := by
  obtain ⟨k, hk⟩ := endpoint_kick hS hT hr hq
  have hc := kick_commutes hr ht hk
  have hd (z : E × E) : T (kick k z) = kick k (T z) := by rw [hk, hc, hk]
  funext z
  have hg := (gain_unchanged hf hd z).trans (gain_unchanged he hc z).symm
  rw [hk] at hg ⊢
  have hz : k (S z).1 = 0 := by
    simp only [gain, kick, norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq] at hg
    exact norm_eq_zero.mp (by nlinarith only [hg] : ‖k (S z).1‖ = 0)
  simp [kick, hz]

/-- Only the initial derivatives of the commuting trajectories are needed. -/
def GeneratedBy (S : E × E → E × E) (F : E → E) : Prop :=
  ∃ φ : ℝ → E × E → E × E, (∀ z, φ 0 z = z) ∧
    (∀ z, HasDerivAt (fun t => φ t z) (z.2, F z.1) 0) ∧
    ∀ t z, S (φ t z) = φ t (S z)

variable {F G : E → E}

theorem GeneratedBy.intertwine (hf : GeneratedBy S F) (hd : Differentiable ℝ S) (z : E × E) :
    fderiv ℝ S z (z.2, F z.1) = ((S z).2, F (S z).1) := by
  obtain ⟨φ, h0, hφ, hc⟩ := hf
  have h := (hd z).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hφ z) (h0 z).symm
  rw [show S ∘ (fun t => φ t z) = fun t => φ t (S z) from funext fun t => hc t z] at h
  exact h.unique (hφ _)

/-- Every remaining acceleration difference is vertical and stays vertical
under the derivative, for every initial momentum. -/
theorem vertical_difference (hf : GeneratedBy S F) (hg : GeneratedBy S G)
    (hd : Differentiable ℝ S) (z : E × E) :
    fderiv ℝ S z (0, F z.1 - G z.1) = (0, F (S z).1 - G (S z).1) := by
  rw [show ((0, F z.1 - G z.1) : E × E) = (z.2, F z.1) - (z.2, G z.1) by simp,
    map_sub, hf.intertwine hd, hg.intertwine hd]
  simp

/-- Dense nondegeneracy in configuration suffices. At each such point the
intersection of vertical kernels over all launch momenta can be used. -/
theorem force_of_endpoint (hS : Symplectic S) (hT : Symplectic T)
    (hr : Reversible S) (ht : Reversible T) (he : Conserves S U) (hv : Conserves T V)
    (hq : ∀ z, (S z).1 = (T z).1) (hf : GeneratedBy S F) (hg : GeneratedBy T G)
    (cf : Continuous F) (cg : Continuous G)
    (dense : Dense {q : E | ∀ v : E, (∀ p : E, (fderiv ℝ S (q, p) (0, v)).1 = 0) → v = 0}) :
    F = G := by
  obtain rfl := phase_of_endpoint hS hT hr ht he hv hq
  refine Continuous.ext_on dense cf cg (fun q h => sub_eq_zero.mp (h _ ?_))
  intro p
  exact congrArg Prod.fst (vertical_difference hf hg hS.diff (q, p))

assert_kernel_only Symplectic.translation
assert_kernel_only endpoint_kick
assert_kernel_only phase_of_endpoint
assert_kernel_only vertical_difference
assert_kernel_only force_of_endpoint

end TetraStereo.Engine.RingSaddle.Endpoint
