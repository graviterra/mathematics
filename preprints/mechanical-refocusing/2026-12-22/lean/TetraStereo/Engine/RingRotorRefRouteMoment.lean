import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteRetune

/-!
# Exact two-block criterion for a pointwise spring discrepancy

The two moment problems are independent. A solution in a single
block needs a correction supported entirely on that block.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Endpoint Refocus
open scoped InnerProductSpace Topology

namespace SpringRange
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {A T P S D : X →L[ℝ] X} {U V : X → ℝ} {F G : X → X} {L : Set ℝ}
  {h t k j : ℝ} {x y z d : X} {E : Submodule ℝ X} {b : Bool}

theorem force_moments (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (e : E = block A T L b) (x : X) :
    moments (spectrum L b) (E.orthogonalProjection x) (-E.orthogonalProjection (F x)) := by
  obtain ⟨B,f,hf,ev⟩ := block_basis r hl hn e
  refine coordinates B f hf fun i => ?_
  have hd := quiet_dark hl hn (block_quiet r hl hn e (B i).property)
  rw [inner_neg_right,Submodule.inner_orthogonalProjection_eq_of_mem_left,
    Submodule.inner_orthogonalProjection_eq_of_mem_left,r.project _ hd,ev,
    real_inner_smul_left,neg_mul,neg_neg]

theorem one_block (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (e : E = block A T L b) {v : E}
    (hm : moments (spectrum L b) (E.orthogonalProjection x) v) :
    ∃ D : X →L[ℝ] X, D.toLinearMap.IsSymmetric ∧ (∀ z, D z ∈ E) ∧ (∀ z ∈ Eᗮ, D z = 0) ∧
      observation F L = observation (fun z => F z + D z) L ∧
      -D x = (v : X) + A (E.starProjection x) := by
  by_cases hu : E.orthogonalProjection x = 0
  · have hv := (hm.resolve_right fun h => h.1 hu).2
    have hp : E.starProjection x = 0 := congrArg E.subtype hu
    refine ⟨0,fun _ _ => by simp,by simp,by simp,?_,?_⟩
    · simp
    · simp [hp,hv]
  obtain ⟨B,f,hf,eq⟩ := realize hm hu
  refine ⟨correction B f A,correction_symm B f r hl hn e,correction_mem B f r hl hn e,
    fun _ hz => correction_zero B f A hz,observation_corrected B f r hl hn e hf,?_⟩
  rw [correction,ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.comp_apply,diagonal_at B f eq]
  abel

theorem decompose (hd : d ∈ resonantSpace A T L) :
    d = (fixedSpace A T L).starProjection d + (flipSpace A T L).starProjection d := by
  let E := flipSpace A T L
  let H := fixedSpace A T L
  have hp := E.starProjection_apply_mem d
  have h : d - E.starProjection d ∈ H :=
    ⟨(resonantSpace A T L).sub_mem hd (flipSpace_le hp),
      Submodule.sub_starProjection_mem_orthogonal d⟩
  have hq : E.starProjection d ∈ Hᗮ := fun z hz => (real_inner_comm _ _).trans (hz.2 _ hp)
  have eq := Submodule.starProjection_eq_self_iff.mpr h
  rw [map_sub,(Submodule.starProjection_apply_eq_zero_iff H).mpr hq,sub_zero] at eq
  exact (eq_add_of_sub_eq eq.symm)

def test (A T : X →L[ℝ] X) (L : Set ℝ) (M : Bool → Set ℝ) (x d : X) : Prop :=
  ∃ (u : fixedSpace A T L) (v : flipSpace A T L),
    moments (M false) ((fixedSpace A T L).orthogonalProjection x) u ∧
    moments (M true) ((flipSpace A T L).orthogonalProjection x) v ∧
    d = ((u : X) + A ((fixedSpace A T L).starProjection x)) +
        ((v : X) + A ((flipSpace A T L).starProjection x))

theorem necessary (r : Split F U A T) (s : Split G V P S) (hl : h ∈ L) (hn : h ≠ 0)
    (he : observation F L = observation G L) (x : X) :
    test A T L (spectrum L) x (F x - G x) := by
  have p : fixedSpace A T L = block A T L false := rfl
  have q : flipSpace A T L = block A T L true := rfl
  refine ⟨_,_,force_moments s hl hn (p.trans (block_eq r s hl hn he false)) x,
    force_moments s hl hn (q.trans (block_eq r s hl hn he true)) x,?_⟩
  change F x - G x = (-(fixedSpace A T L).starProjection (G x) +
    A ((fixedSpace A T L).starProjection x)) + (-(flipSpace A T L).starProjection (G x) +
    A ((flipSpace A T L).starProjection x))
  rw [decompose (r.hidden_resonant hl hn s.work he x),map_sub,map_sub,
    projected r hl hn p,projected r hl hn q]
  abel

theorem sufficient (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (ht : test A T L (spectrum L) x d) :
    ∃ D : X →L[ℝ] X, D.toLinearMap.IsSymmetric ∧
      observation F L = observation (fun z => F z + D z) L ∧ -D x = d := by
  obtain ⟨u,v,hu,hv,rfl⟩ := ht
  have p : fixedSpace A T L = block A T L false := rfl
  have q : flipSpace A T L = block A T L true := rfl
  obtain ⟨D,hd,_,zero,eo,ed⟩ := one_block r hl hn p hu
  have s := add_split r hd
  obtain ⟨C,hc,_,_,ec,eq⟩ := one_block s hl hn
    (q.trans (block_eq r s hl hn eo true)) hv
  have orth : (flipSpace A T L).starProjection x ∈ (fixedSpace A T L)ᗮ :=
    fun z hz => (real_inner_comm _ _).trans (hz.2 _ ((flipSpace A T L).starProjection_apply_mem x))
  refine ⟨D+C,hd.add hc,?_,?_⟩
  · simpa only [ContinuousLinearMap.add_apply,add_assoc] using eo.trans ec
  · rw [ContinuousLinearMap.add_apply,zero _ orth,add_zero] at eq
    rw [ContinuousLinearMap.add_apply,neg_add,ed,eq]

assert_kernel_only force_moments
assert_kernel_only one_block
assert_kernel_only decompose
assert_kernel_only test
assert_kernel_only necessary
assert_kernel_only sufficient

end SpringRange

end TetraStereo.Engine.RingSaddle.Passage
end
