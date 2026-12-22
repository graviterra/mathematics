import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorCensusVisible
import TetraStereo.Engine.RingRotorVolumeNorm

/-!
# Returning from an observed destination

For a regular trajectory each first-order departure displacement can
be realized as an arrival displacement by varying only the launch
velocity at the reversed endpoint. This supplies a common source for
testing the cost differences.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Census

open Set Filter Endpoint
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {U V : X → ℝ} {F G : X → X} {L : Set ℝ}
  {h B C : ℝ} {z : X × X} {x : X} {D : Set X}

theorem reversed_variation (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (z w : X × X) (h : ℝ) :
    jacobian hc (rev (hc.atTime h z)) h (rev (jacobian hc z h w)) = rev w := by
  let R := (ContinuousLinearMap.fst ℝ X X).prod (-(ContinuousLinearMap.snd ℝ X X))
  have hr (v : X × X) : HasFDerivAt rev R v := R.hasFDerivAt
  have hd' (v : X × X) := ((linearization hc hd v).2 h).hasFDerivAt
  have hv := (hd' (rev (hc.atTime h z))).comp z
    ((hr (hc.atTime h z)).comp z (hd' z))
  have he : hc.atTime h ∘ rev ∘ hc.atTime h = rev := funext (reversible hc hd h)
  rw [he] at hv
  exact DFunLike.congr_fun (hv.unique (hr z)) w

theorem reverse_surjective (hc : Complete F) (hd : ContDiff ℝ 1 F)
    (hh : h ∉ conjugate (jacobian hc z)) (x : X) :
    ∃ u : X, (jacobian hc (rev (hc.atTime h z)) h (0,u)).1 = x := by
  obtain ⟨u,hu⟩ := regular_surjective hh (jacobian hc z h (x,0)).1
  let w : X × X := (x,0) - (0,u)
  have hz : (jacobian hc z h w).1 = 0 := by simp only [w,map_sub,Prod.fst_sub,hu,sub_self]
  have hr : rev (jacobian hc z h w) = (0,-(jacobian hc z h w).2) := Prod.ext hz rfl
  refine ⟨-(jacobian hc z h w).2,?_⟩
  rw [← hr,reversed_variation hc hd z w h]
  exact sub_zero _

omit [FiniteDimensional ℝ X] in
theorem edge_closure (hc : Complete F) (hu : Work F U) (hl : h ∈ closure L)
    (hb : kinetic z.2 < B) :
    Edge (limit (travel F L)) z.1 (hc.atTime h z).1 ∧
      cost (limit (travel F L)) z.1 (hc.atTime h z).1 < B := by
  obtain ⟨r,hr,hr'⟩ := exists_between hb
  have hp : Continuous (fun t => hc.atTime t z) :=
    continuous_iff_continuousAt.mpr fun t => (hc.solves z t).continuousAt
  have hh : Continuous (fun t => (z.1,(hc.atTime t z).1,r)) :=
    continuous_const.prodMk (hp.fst.prodMk continuous_const)
  have hv : r ∈ limit (travel F L) z.1 (hc.atTime h z).1 := by
    apply closure_minimal _ (isClosed_closure.preimage hh) hl
    intro t ht
    exact subset_closure (s := possible (travel F L)) ⟨kinetic z.2,
      ⟨_,_,t,hc.run z,ht,by rw [hc.start],rfl,by rw [hc.start]⟩,hr⟩
  exact ⟨⟨r,hv⟩,(csInf_le ((hu.limit L).lower _ _) hv).trans_lt hr'⟩

omit [FiniteDimensional ℝ X] in
theorem link_closure (hc : Complete F) (hd : ContDiff ℝ 1 F) (hu : Work F U)
    (hl : h ∈ closure L) (h₁ : kinetic z.2 < B) (h₂ : kinetic (hc.atTime h z).2 < B) :
    link (limit (travel F L)) B z.1 (hc.atTime h z).1 := by
  have ha := edge_closure hc hu hl h₁
  have hb := edge_closure hc hu hl (z := rev (hc.atTime h z)) (B := B)
    (by simpa [rev,kinetic] using h₂)
  rw [reversible hc hd h z] at hb
  exact ⟨ha.1,hb.1,ha.2,hb.2⟩

assert_kernel_only reversed_variation
assert_kernel_only reverse_surjective
assert_kernel_only edge_closure
assert_kernel_only link_closure

end TetraStereo.Engine.RingSaddle.Passage.Census
end
