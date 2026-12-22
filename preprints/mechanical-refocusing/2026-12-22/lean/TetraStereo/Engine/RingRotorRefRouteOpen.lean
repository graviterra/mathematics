import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRouteRank

/-!
# Local exact routes in the common visible directions

An auxiliary projection completes the derivative to an isomorphism.
Continuity and the two-sign obstruction confine nearby chart outputs
to a single affine subspace, where the auxiliary term has to vanish.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Set Filter Endpoint Refocus
open scoped InnerProductSpace Topology

namespace VariableTime
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {A T D : X →L[ℝ] X} {U : X → ℝ} {F : X → X} {L : Set ℝ}
  {h t k : ℝ} {x y z d p : X} {n m : ℕ}


variable [FiniteDimensional ℝ X]

theorem finish (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ L) (hn : h ≠ 0) (k : ℕ) (c : Charts (leg F L) x n D)
    (hx : ∀ w ∈ quiet A T L, D w = 0) (hi : ∀ u, D u ∈ (quiet A T L)ᗮ)
    (hk : Module.finrank ℝ (D + (quiet A T L).starProjection).ker ≤ k) :
    ∃ m ≤ n+k, ∃ B, Charts (leg F L) x m B ∧ (B + (quiet A T L).starProjection).range = ⊤ := by
  induction k generalizing n D with
  | zero =>
    have he := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    exact ⟨n,le_rfl,D,c,LinearMap.ker_eq_bot_iff_range_eq_top.mp he⟩
  | succ k ih =>
    by_cases hb : (D + (quiet A T L).starProjection).range = ⊤
    · exact ⟨n,by omega,D,c,hb⟩
    obtain ⟨t,ht,p,v,he,hv⟩ := column r ha hl hn hx hb x
    obtain ⟨l,hl',hs⟩ := increase hi hb hv
    have lt := Submodule.finrank_lt_finrank_of_lt hs
    have ho : ∀ᶠ z in 𝓝 (rev (r.complete.atTime |t| (x,p))),
        leg F L z.1 (r.complete.atTime |t| z).1 :=
      Eventually.of_forall fun z => ⟨t,ht,_,_,r.complete.run z,by rw [r.complete.start],rfl⟩
    rw [show n+k.succ = n+1+k by omega]
    refine ih (c.via r.regular p v l ho) ?_ ?_ (by omega)
    · intro w hw
      simp [hx w hw,hl' w hw]
    · intro u
      exact (quiet A T L)ᗮ.add_mem (hi u) ((quiet A T L)ᗮ.smul_mem _ he)

theorem covers (r : Split F U A T) (hl : h ∈ L) (hn : h ≠ 0)
    (c : Charts (leg F L) x n D) (hb : (D + (quiet A T L).starProjection).range = ⊤) :
    ∀ᶠ y in 𝓝 x, y-x ∈ (quiet A T L)ᗮ → Route (leg F L) x n y := by
  let W := quiet A T L
  obtain ⟨f,hf,df,cf⟩ := c
  have same : ∀ᶠ z in 𝓝 (0:X), f z-x ∈ Wᗮ := by
    have alt := cf.mono (fun _ a => confined r hl hn (a.legs (leg_symm F L)))
    by_cases h : x-flip A T L x ∈ Wᗮ
    · have e : flip A T L x-x ∈ Wᗮ := by simpa using Wᗮ.neg_mem h
      exact alt.mono fun _ a => a.elim id (fun b => subtract_trans b e)
    have op : ∀ᶠ z in 𝓝 (0:X), f z - flip A T L x ∉ Wᗮ := by
      have hc : ContinuousAt (fun z => f z - flip A T L x) 0 :=
        df.hasFDerivAt.continuousAt.sub continuousAt_const
      have he : ∀ᶠ y in 𝓝 (f 0 - flip A T L x), y ∉ Wᗮ := by
        rw [hf]
        exact Wᗮ.closed_of_finiteDimensional.isOpen_compl.mem_nhds h
      exact hc.eventually he
    exact (alt.and op).mono fun _ a => a.1.resolve_right a.2
  have dg := df.add (W.starProjection.hasStrictFDerivAt (x := 0))
  have ht := dg.map_nhds_eq_of_surj hb
  simp only [Pi.add_apply,hf,map_zero,add_zero] at ht
  rw [← ht,Filter.eventually_map]
  filter_upwards [same,cf] with z hz a
  change f z + W.starProjection z - x ∈ Wᗮ → Route (leg F L) x n (f z + W.starProjection z)
  intro h
  have hm : W.starProjection z ∈ Wᗮ := by
    simpa only [sub_sub_sub_cancel_right,add_sub_cancel_left] using Wᗮ.sub_mem h hz
  have he := inner_self_eq_zero.mp (hm _ (W.starProjection_apply_mem z))
  rwa [he,add_zero]

/-- The number of local return pairs is at most the visible dimension. -/
theorem local_routes (r : Split F U A T) (ha : AnalyticOnNhd ℝ F univ)
    (hl : h ∈ L) (hn : h ≠ 0) (x : X) :
    ∃ n ≤ Module.finrank ℝ (quiet A T L)ᗮ,
      ∀ᶠ y in 𝓝 x, y-x ∈ (quiet A T L)ᗮ → Route (leg F L) x n y := by
  let W := quiet A T L
  have e : W.starProjection.ker = Wᗮ := by
    ext u
    exact Submodule.starProjection_apply_eq_zero_iff W
  obtain ⟨n,hn',B,c,hb⟩ := finish r ha hl hn (Module.finrank ℝ Wᗮ)
    (Charts.stay (leg F L) x) (by simp) (by simp) (by rw [zero_add,e])
  exact ⟨n,by simpa using hn',covers r hl hn c hb⟩

assert_kernel_only finish
assert_kernel_only covers
assert_kernel_only local_routes

end VariableTime

end TetraStereo.Engine.RingSaddle.Passage
end
