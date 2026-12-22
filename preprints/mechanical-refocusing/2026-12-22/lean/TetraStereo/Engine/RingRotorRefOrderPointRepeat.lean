import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefOrderPointFixed

/-!
# Arbitrarily large rank-one changes in any reversing direction

Conjugating by a reflection rotates an existing resonance onto an
arbitrary line of the reversing block. Repeated tripling on the original
axis gives a sequence of matching smooth gradient rivals with a common
baseline after conjugation.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus

open Set
open scoped InnerProductSpace Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X}
  {L M : Set ℝ} {h t k : ℝ} {x y d : X}

theorem Axis.tripled (a : Axis F d k) : Axis (triple F d k) d (3*k) := by
  refine ⟨a.unit,mul_pos (by norm_num) a.positive,fun x => ?_,fun x s => ?_⟩
  · rw [triple,inner_sub_right,a.project,extra_apply,real_inner_smul_right,a.unit]
    ring
  · rw [triple,triple,extra_apply,extra_apply,a.shift,inner_add_right,
      real_inner_smul_right,a.unit]
    module

theorem Axis.repeat_triple (a : Axis F d k) (hc : Complete F) (hf : ContDiff ℝ 1 F)
    (hu : Work F U) (hs : ∀ t ∈ L, Real.sin (k*t) = 0) (n : ℕ) :
    ∃ (G : X → X) (V : X → ℝ) (hg : Complete G), Work G V ∧ ContDiff ℝ 1 G ∧
      (∀ t ∈ L, hc.atTime t = hg.atTime t) ∧
      (∀ x, F x - G x = ((9^n-1)*k^2*⟪d,x⟫_ℝ) • d) ∧
      Axis G d (3^n*k) ∧ ∀ t ∈ L, Real.sin (3^n*k*t) = 0 := by
  induction n with
  | zero =>
    simp only [pow_zero,sub_self,zero_mul,zero_smul,one_mul]
    exact ⟨F,U,hc,hu,hf,fun _ _ => rfl,fun _ => sub_self _,a,hs⟩
  | succ n ih =>
    obtain ⟨G,V,hg,hv,hd,eq,de,b,s⟩ := ih
    rw [pow_succ' (3:ℝ),mul_assoc]
    refine ⟨_,_,b.triple_complete hg,triple_work hv,triple_regular hd,
      fun t ht => (eq t ht).trans (b.triple_phase hg hd (s t ht)),?_,b.tripled,?_⟩
    · intro x
      rw [triple,extra_apply,sub_sub_eq_add_sub,add_sub_right_comm,de,
        ← add_smul,pow_succ (9:ℝ),mul_pow,← pow_mul,mul_comm n 2,pow_mul]
      congr 1
      ring
    · intro t ht
      rw [mul_assoc,Real.sin_three_mul,s t ht]
      norm_num

/-- A reflection transports any unit vector of a subspace to any other
and acts trivially modulo that subspace. -/
theorem rotate_inside {W : Submodule ℝ X} (hx : x ∈ W) (hy : y ∈ W)
    (hxy : ‖x‖ = ‖y‖) :
    ∃ R : X ≃ₗᵢ[ℝ] X, R.symm x = y ∧ ∀ z, R z - z ∈ W := by
  let K := Submodule.span ℝ {x-y}
  have hk : K ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (W.sub_mem hx hy))
  refine ⟨Kᗮ.reflection,Submodule.reflection_sub hxy,fun z => ?_⟩
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_apply,neg_sub,
    sub_right_comm,sub_self,zero_sub,two_smul]
  have hm := hk (K.starProjection_apply_mem z)
  exact W.neg_mem (W.add_mem hm hm)

variable [FiniteDimensional ℝ X] {e : X}

theorem Split.repeated_shift (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (u : Resonance A T L d k) (hf : changesSign L k)
    (he : e ∈ flipSpace A T L) (hen : ‖e‖ = 1) :
    ∃ B : X → X, ∀ n : ℕ, ∀ b ∈ fixedSpace A T L, ∃ (G : X → X) (V : X → ℝ), Complete G ∧
      ContDiff ℝ 1 G ∧ Work G V ∧ observation F L = observation G L ∧
      ∀ x, F x - G x = B x + ((9^n-1)*k^2*⟪e,x⟫_ℝ) • e + b := by
  have hd : d ∈ flipSpace A T L := Submodule.subset_span ⟨k,u,hf⟩
  have hdn : ‖d‖ = ‖e‖ := by
    have eq := u.unit
    rw [real_inner_self_eq_norm_sq] at eq
    rw [hen]
    nlinarith [norm_nonneg d]
  obtain ⟨R,rd,hr⟩ := rotate_inside hd he hdn
  refine ⟨fun x => F x - R.symm (F (R x)),fun n b hb => ?_⟩
  obtain ⟨c,hc,ac⟩ := r.fixed_preimage hl hn ((fixedSpace A T L).neg_mem hb)
  have dark : T c = 0 := by
    apply quiet_dark hl hn
    rw [quiet_eq_span r.symm hl hn]
    exact hc.1
  have rb : R.symm b = b := by
    apply ext_inner_left ℝ
    intro z
    have hz := hb.2 _ (hr z)
    rwa [inner_sub_left,sub_eq_zero,R.inner_map_eq_flip] at hz
  obtain ⟨G,V,hg,hv,reg,hp,diff,_⟩ :=
    (r.axis d k u).repeat_triple r.complete r.regular r.work u.times n
  refine ⟨_,_,pull_complete hg R c,pull_regular reg R c,pull_work hv R c,
    r.pull_equivalent hl hn hr hc hg reg hp,fun x => ?_⟩
  have eq := congrArg R.symm (diff (R x + c))
  have proj : ⟪d,R x⟫_ℝ = ⟪e,x⟫_ℝ := by
    rw [← rd,R.symm.inner_map_eq_flip,R.symm_symm]
  rw [map_sub,map_smul,rd,inner_add_right,proj,hc.2 _ hd,add_zero,r.shift c dark,
    show A c = -b from ac,map_add,map_neg,rb] at eq
  rw [← eq]
  change F x - R.symm (G (R x+c)) = F x - R.symm (F (R x)) +
    (R.symm (F (R x)) + -b - R.symm (G (R x+c))) + b
  abel

theorem Split.repeated_defect (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (u : Resonance A T L d k) (hf : changesSign L k)
    (he : e ∈ flipSpace A T L) (hen : ‖e‖ = 1) :
    ∃ B : X → X, ∀ n : ℕ, ∃ (G : X → X) (V : X → ℝ), Complete G ∧
      ContDiff ℝ 1 G ∧ Work G V ∧ observation F L = observation G L ∧
      ∀ x, F x - G x = B x + ((9^n-1)*k^2*⟪e,x⟫_ℝ) • e := by
  obtain ⟨B,rep⟩ := r.repeated_shift hl hn u hf he hen
  exact ⟨B,fun n => by simpa only [add_zero] using rep n 0 (fixedSpace A T L).zero_mem⟩

assert_kernel_only Axis.tripled
assert_kernel_only Axis.repeat_triple
assert_kernel_only rotate_inside
assert_kernel_only Split.repeated_shift
assert_kernel_only Split.repeated_defect

end TetraStereo.Engine.RingSaddle.Passage.Refocus
end
