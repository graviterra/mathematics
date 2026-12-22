import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefFinitePatterns

/-!
# Finite sampling of an arbitrary family of analytic images

One spanning set gives a finite list of normalized binary patterns. One
additional generic destination per independent variation tests the entire
list at once. The set of samples is chosen before the direction and scale.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.FiniteCloud

open Set Filter
open scoped InnerProductSpace Topology

variable {I X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def displacement (x : X) (e : I → X) (i : I) := e i - x

def variation (e : I → X) (f : I → X → X) (i : I) := e i - f i 0

/-- Test all normalized patterns in one open window. -/
theorem window {J : Type} [Fintype J] (R : J → X) (x : X) {f : X → X}
    (ha : AnalyticOnNhd ℝ f univ) {D : Set X} (hw : ∀ᶠ u in 𝓝 0, f u ∈ D) :
    ∃ y ∈ D, ∀ b, (⟪R b,y-x⟫_ℝ = 0 ∨ ⟪R b,y-x⟫_ℝ = 1) →
      ∀ z, ⟪R b,f z-x⟫_ℝ = ⟪R b,f 0-x⟫_ℝ := by
  let g := fun b z => ⟪R b,f z-x⟫_ℝ
  have h (b) : AnalyticOnNhd ℝ (g b) univ := fun z hz =>
    ((innerSL ℝ (R b)).analyticAt _).comp ((ha z hz).sub analyticAt_const)
  obtain ⟨u,hu,hg⟩ := generic g h hw ((finite_singleton (1 : ℝ)).insert 0)
  exact ⟨f u,hu,fun b h' => hg b h'⟩

/-- The observed points need only lie in analytic families containing an
open window of observed points around the parameter origin. No finiteness
or countability assumption on the families is needed. -/
theorem sample [FiniteDimensional ℝ X] (x : X) (e : I → X) (f : I → X → X)
    (ha : ∀ i, AnalyticOnNhd ℝ (f i) univ)
    (hw : ∀ i, ∀ᶠ u in 𝓝 0, f i u ∈ range e)
    (he : ∀ i, ∃ u, f i u = e i) :
    ∃ S : Finset X, (↑S : Set X) ⊆ range e ∧
      S.card ≤ rank (displacement x e) + rank (variation e f) ∧
      ∀ (d : X) (a : ℝ), (∀ y ∈ S, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a) →
        (∀ i, ⟪d,variation e f i⟫_ℝ = 0) ∧
        (a = 0 → ∀ i, ⟪d,e i-x⟫_ℝ = 0) := by
  classical
  obtain ⟨j,hj⟩ := select (displacement x e)
  obtain ⟨k,hk⟩ := select (variation e f)
  obtain ⟨R,hR⟩ := patterns (displacement x e ∘ j)
  choose y hy test using fun l => window R x (ha (k l)) (hw (k l))
  let S := Finset.univ.image (e ∘ j)
  let T := Finset.univ.image y
  have hj' (i) : e (j i) ∈ S :=
    Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hy' (l) : y l ∈ T :=
    Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩
  refine ⟨S ∪ T,?_,?_,fun d a hd => ?_⟩
  · intro z hz
    change z ∈ S ∪ T at hz
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact mem_range_self (j i)
    · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h
      exact hy l
  · apply (Finset.card_union_le S T).trans
    exact Nat.add_le_add (Finset.card_image_le.trans (by simp))
      (Finset.card_image_le.trans (by simp))
  obtain ⟨b,hb⟩ := hR d a fun i => hd _ (Finset.mem_union_left T (hj' i))
  rw [hj] at hb
  have scale (z : X) (hz : z ∈ range e) : ⟪d,z-x⟫_ℝ = a * ⟪R b,z-x⟫_ℝ := by
    obtain ⟨i,rfl⟩ := hz
    exact hb _ (Submodule.subset_span (mem_range_self (f := displacement x e) i))
  refine ⟨?_,fun hz i => by rw [scale _ (mem_range_self i),hz,zero_mul]⟩
  have inc : Submodule.span ℝ (range (variation e f)) ≤
      LinearMap.ker (innerSL ℝ d).toLinearMap := by
    rw [← hk]
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    change ⟪d,e (k l)-f (k l) 0⟫_ℝ = 0
    rw [← sub_sub_sub_cancel_right (e (k l)) (f (k l) 0) x,inner_sub_right,
      scale _ (mem_range_self _),scale _ (hw _).self_of_nhds]
    rcases eq_or_ne a 0 with rfl|hn
    · rw [zero_mul,zero_mul,sub_self]
    have ht := hd _ (Finset.mem_union_right S (hy' l))
    rw [scale _ (hy l)] at ht
    have hs : ⟪R b,y l-x⟫_ℝ = 0 ∨ ⟪R b,y l-x⟫_ℝ = 1 :=
      ht.imp (fun h => (mul_eq_zero.mp h).resolve_left hn)
        (fun h => mul_left_cancel₀ hn (h.trans (mul_one a).symm))
    obtain ⟨u,hu⟩ := he (k l)
    rw [← hu,test l b hs u,sub_self]
  exact fun i => inc (Submodule.subset_span (mem_range_self i))

assert_kernel_only window
assert_kernel_only sample

end TetraStereo.Engine.RingSaddle.Passage.FiniteCloud
end
