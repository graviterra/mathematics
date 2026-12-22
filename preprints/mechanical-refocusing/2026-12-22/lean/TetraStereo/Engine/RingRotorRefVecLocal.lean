import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefIsolate

/-!
# Local separation of vector-valued bond laws on a single loop

A compensated change can be chosen continuously in the imposed displacement.
This localizes the two-edge argument to any neighborhood of a configuration,
without regularity assumptions on the individual force laws.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage

open Filter
open scoped InnerProductSpace Topology

variable {X Y ι : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y} {a i : ι}
    {k : ι → ℝ} {W : Submodule ℝ X} {f g : ι → Y → Y} {x : X}

/-- Choose releases on a basis and extend linearly. -/
theorem SingleLoop.release_linear (l : SingleLoop J a) (hi : i ≠ a) :
    ∃ u : Y →L[ℝ] X, ∀ z, Release J a i z (u z) := by
  let b := Module.finBasis ℝ Y
  choose v hv using fun j => l.release i hi (b j)
  refine ⟨b.constrL v, fun z => ?_⟩
  have test (j : ι) (A : Y →ₗ[ℝ] Y) (h : ∀ t, J j (v t) = A (b t)) :
      J j (b.constrL v z) = A z := by
    have eq : (J j).toLinearMap.comp (b.constrL v).toLinearMap = A := by
      apply b.ext
      intro t
      change J j (b.constrL v (b t)) = A (b t)
      rw [b.constrL_basis, h]
    exact DFunLike.congr_fun eq z
  exact ⟨test a (-LinearMap.id) (fun t => (hv t).anchor),
    test i LinearMap.id (fun t => (hv t).here),
    fun j hj ha => test j 0 (fun t => (hv t).rest j hj ha)⟩

/-- Laws vanishing at zero must vanish near zero if their assembly locally
lies in an invariant subspace invisible on the anchor. -/
theorem SingleLoop.lock_near (l : SingleLoop J a)
    (hg : ∀ j, g j 0 = 0) (hs : ∀ᶠ y in 𝓝 (0:X), assembled J g y ∈ W)
    (hd : ∀ u ∈ W, J a u = 0) (hv : ∀ u ∈ W, linearBonds J k u ∈ W)
    (hk : ∀ j, k j ≠ 0) (i : ι) : ∀ᶠ z in 𝓝 (0:Y), g i z = 0 := by
  have pair (j : ι) (hj : j ≠ a) : ∀ᶠ z in 𝓝 (0:Y),
      (J j).adjoint (g j z) + (J a).adjoint (g a (-z)) ∈ W := by
    obtain ⟨u,hu⟩ := l.release_linear hj
    have ht : Tendsto u (𝓝 0) (𝓝 0) := by simpa using u.continuous.tendsto 0
    filter_upwards [ht.eventually hs] with z hz
    rwa [(hu z).sum_pair hj g hg] at hz
  have hn : Tendsto (fun z : Y => -z) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0:Y)
  have ha : ∀ᶠ z in 𝓝 (0:Y), g a z = 0 := by
    obtain ⟨j,hj,ho⟩ := l.disjoint
    filter_upwards [hn.eventually (pair j hj)] with z hz
    have h := hd _ hz
    rw [map_add,ho,zero_add,neg_neg] at h
    apply l.anchor_injective
    refine inner_self_eq_zero.mp (show ⟪(J a).adjoint (g a z),(J a).adjoint (g a z)⟫_ℝ = 0 from ?_)
    rw [ContinuousLinearMap.adjoint_inner_left,h,inner_zero_right]
  rcases eq_or_ne i a with rfl | hi
  · exact ha
  filter_upwards [pair i hi, hn.eventually ha] with z hz he
  apply l.no_edge hi hk hd hv
  rwa [he,map_zero,add_zero] at hz

/-- Near the current displacement, centered bond laws agree edge by edge. -/
theorem SingleLoop.rigid_near (l : SingleLoop J a)
    (hs : ∀ᶠ y in 𝓝 x, assembled J f y - assembled J g y ∈ W)
    (hd : ∀ u ∈ W, J a u = 0) (hv : ∀ u ∈ W, linearBonds J k u ∈ W)
    (hk : ∀ j, k j ≠ 0) (i : ι) :
    ∀ᶠ z in 𝓝 (J i x), g i z - g i (J i x) = f i z - f i (J i x) := by
  let d := fun j y => (f j (J j x + y) - g j (J j x + y)) - (f j (J j x) - g j (J j x))
  have ht : Tendsto (fun y => x + y) (𝓝 (0:X)) (𝓝 x) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun y => x + y)).tendsto 0
  have hm : ∀ᶠ y in 𝓝 (0:X), assembled J d y ∈ W := by
    filter_upwards [ht.eventually hs] with y hy
    simpa only [d,assembled,map_add,map_sub,Finset.sum_sub_distrib] using W.sub_mem hy hs.self_of_nhds
  have hz : Tendsto (fun z => z - J i x) (𝓝 (J i x)) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const :
      Continuous (fun z => z - J i x)).tendsto (J i x)
  filter_upwards [hz.eventually (l.lock_near (fun j => by simp [d]) hm hd hv hk i)] with z he
  simp only [d,add_sub_cancel,sub_eq_zero] at he
  exact (sub_eq_sub_iff_sub_eq_sub.mp he).symm

/-- Two sets of edge forces give the same load at a configuration exactly
when their offsets at that configuration are equal on all edges. -/
theorem SingleLoop.same_load_iff (l : SingleLoop J a) (f g : ι → Y → Y) (x : X) :
    assembled J g x = assembled J f x ↔
      ∃ c : Y, ∀ i, g i (J i x) = c + f i (J i x) := by
  classical
  let d := fun i => g i (J i x) - f i (J i x)
  have test (u : X) :
      ⟪assembled J g x - assembled J f x,u⟫_ℝ = ∑ i, ⟪d i,J i u⟫_ℝ := by
    simp only [assembled,d,inner_sub_left,sum_inner,ContinuousLinearMap.adjoint_inner_left,
      Finset.sum_sub_distrib]
  constructor
  · intro e
    refine ⟨d a, fun i => sub_eq_iff_eq_add.mp (show d i = d a from ?_)⟩
    rcases eq_or_ne i a with hi | hi
    · rw [hi]
    obtain ⟨u,hu⟩ := l.release i hi (d i - d a)
    have eq := test u
    have hs : ({i,a} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    rw [e,sub_self,inner_zero_left,← Finset.sum_subset hs] at eq
    · rw [Finset.sum_pair hi,hu.here,hu.anchor,inner_neg_right,← sub_eq_add_neg,
        ← inner_sub_left] at eq
      exact sub_eq_zero.mp (inner_self_eq_zero.mp eq.symm)
    · intro j _ hj
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
      rw [hu.rest j hj.1 hj.2,inner_zero_right]
  · rintro ⟨c,hc⟩
    have hd (i : ι) : d i = c := sub_eq_iff_eq_add.mpr (hc i)
    apply sub_eq_zero.mp
    apply ext_inner_right ℝ
    intro u
    simp only [test,hd,← inner_sum,l.closes,inner_zero_right,inner_zero_left]

/-- Adding a common constant to all edge laws leaves the full force unchanged. -/
theorem SingleLoop.common_shift (l : SingleLoop J a) (f : ι → Y → Y) (c : Y) :
    assembled J (fun i z => c + f i z) = assembled J f :=
  funext fun x => (l.same_load_iff _ _ x).mpr ⟨c, fun _ => rfl⟩

assert_kernel_only SingleLoop.release_linear
assert_kernel_only SingleLoop.lock_near
assert_kernel_only SingleLoop.rigid_near
assert_kernel_only SingleLoop.same_load_iff
assert_kernel_only SingleLoop.common_shift

end TetraStereo.Engine.RingSaddle.Passage
end
