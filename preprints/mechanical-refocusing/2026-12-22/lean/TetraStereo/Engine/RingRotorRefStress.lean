import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefRingLaw
import TetraStereo.Engine.RingRotorRefPatchLaw

/-! # Scalar stress tests on assembled vector laws on a simple graph -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage
open Filter Set Refocus
open scoped Topology InnerProductSpace

variable {X Y ι V Q : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [Fintype ι] {J : ι → X →L[ℝ] Y}
  {W : Submodule ℝ X} {g f : ι → Y → Y} {x : X}

/-- Physical unit moves at the vertices. No parallel edges or loops. -/
structure Incidence (V : Type) (J : ι → X →L[ℝ] Y) where
  move : V → Y →L[ℝ] X
  s : V → ι → ℝ
  shift : ∀ v i z, J i (move v z) = s v i • z
  sign : ∀ v i, s v i = 1 ∨ s v i = -1 ∨ s v i = 0
  simple : ∀ i, ∃ u v, s u i = 1 ∧ s v i = -1 ∧ ∀ j, j ≠ i → s u j = 0 ∨ s v j = 0

/-- Rows of the projection transverse to the invisible space.
Only their action on a single pulled-back edge is needed. -/
structure Rows (Q : Type) (J : ι → X →L[ℝ] Y) (W : Submodule ℝ X) where
  read : Q → X →ₗ[ℝ] Y
  d : Q → ι → ℝ
  edge : ∀ q i z, read q ((J i).adjoint z) = d q i • z
  kill : ∀ q y, y ∈ W → read q y = 0

namespace Incidence

variable (G : Incidence V J) (P : Rows Q J W)

def Free := ∀ c : ι → ℝ, (∀ v q, ∑ i, P.d q i * G.s v i * c i = 0) → ∀ i, c i = 0

def Silent (P : Rows Q J W) (g : ι → Y → Y) (y : X) :=
  ∀ q, ∑ i, P.d q i • g i (J i y) = 0

theorem silence (P : Rows Q J W) (h : assembled J g x ∈ W) : Silent P g x := by
  intro q
  simpa only [assembled,map_sum,P.edge] using P.kill q _ h

theorem odd (hz : ∀ i, g i 0 = 0) {z : Y}
    (hh : ∀ v, Silent P g (G.move v z))
    (hj : ∀ u v, Silent P g (G.move u z + G.move v z))
    (i : ι) (q : Q) : P.d q i • g i (-z) = -(P.d q i • g i z) := by
  classical
  obtain ⟨u,v,hu,hv,ho⟩ := G.simple i
  have e : (∑ j, P.d q j • g j (J j (G.move u z + G.move v z))) -
      (∑ j, P.d q j • g j (J j (G.move u z))) -
      (∑ j, P.d q j • g j (J j (G.move v z))) = 0 := by
    rw [hj u v q,hh u q,hh v q,sub_zero,sub_zero]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
  · simp only [map_add,G.shift,hu,hv,one_smul,neg_smul,add_neg_cancel,hz,smul_zero,zero_sub] at e
    exact (sub_eq_zero.mp e).symm
  · intro j _ hji
    rcases ho j hji with h|h <;> simp [G.shift,h,hz]

theorem detect (free : G.Free P) (hz : ∀ i, g i 0 = 0) {z : Y}
    (hh : ∀ v, Silent P g (G.move v z))
    (hj : ∀ u v, Silent P g (G.move u z + G.move v z)) (i : ι) : g i z = 0 := by
  refine inner_self_eq_zero.mp (show ⟪g i z,g i z⟫_ℝ = 0 from ?_)
  apply free (fun j => ⟪g j z,g i z⟫_ℝ) _ i
  intro v q
  have he : (∑ j, (P.d q j * G.s v j) • g j z) = 0 := by
    refine Eq.trans ?_ (hh v q)
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [G.shift]
    rcases G.sign v j with h|h|h
    · simp [h]
    · rw [h,neg_one_smul,G.odd P hz hh hj j q]; simp
    · simp [h,hz]
  simpa only [sum_inner,real_inner_smul_left,inner_zero_left] using
    congrArg (fun y => ⟪y,g i z⟫_ℝ) he

def inc (J : ι → X →L[ℝ] Y) (f g : ι → Y → Y) (x : X) (i : ι) (z : Y) :=
  f i (J i x + z) - g i (J i x + z) - (f i (J i x) - g i (J i x))

theorem diff (P : Rows Q J W) {y : X} (hx : assembled J f x - assembled J g x ∈ W)
    (hy : assembled J f (x+y) - assembled J g (x+y) ∈ W) :
    Silent P (inc J f g x) y := by
  apply silence
  simpa only [assembled,map_add,map_sub,Finset.sum_sub_distrib,inc] using W.sub_mem hy hx

theorem rigid (free : G.Free P) (h : ∀ y, assembled J f y - assembled J g y ∈ W)
    (i : ι) (z : Y) : f i z - g i z = f i 0 - g i 0 := by
  have e := G.detect P free (g := inc J f g 0) (by simp [inc]) (z := z)
    (fun _ => diff P (h 0) (h _)) (fun _ _ => diff P (h 0) (h _)) i
  simpa [inc,sub_eq_zero] using e

theorem local_rigid [Fintype V] (free : G.Free P)
    (h : ∀ᶠ y in 𝓝 x, assembled J f y - assembled J g y ∈ W) :
    ∀ᶠ z in 𝓝 (0:Y), ∀ i, inc J f g x i z = 0 := by
  have hs : ∀ᶠ y in 𝓝 (0:X), Silent P (inc J f g x) y := by
    have he : Tendsto (fun y => x + y) (𝓝 (0:X)) (𝓝 x) := by
      simpa using (continuous_const.add continuous_id : Continuous (fun y : X => x+y)).tendsto 0
    exact (he.eventually h).mono fun _ e => diff P h.self_of_nhds e
  have move (m : Y →L[ℝ] X) : ∀ᶠ z in 𝓝 (0:Y), Silent P (inc J f g x) (m z) :=
    (show Tendsto m (𝓝 0) (𝓝 0) by simpa using m.continuous.tendsto 0).eventually hs
  filter_upwards [eventually_all.mpr (fun v => move (G.move v)),
    eventually_all.mpr (fun u => eventually_all.mpr (fun v => move (G.move u + G.move v)))]
    with z hh hj
  exact G.detect P free (by simp [inc]) hh hj

assert_kernel_only rigid
assert_kernel_only local_rigid
end Incidence
end TetraStereo.Engine.RingSaddle.Passage
end
