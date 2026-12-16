import TetraStereo.Combinatorics.LeapInverseSheets

/-!
# Exact diameter and continuous maximizers

One pair of paths realizes the largest possible distance under all
block budgets simultaneously, for every point of every positive power
trajectory. The trajectories start together at the origin.
-/
namespace TetraStereo.Combinatorics.Inverse
open Set
noncomputable section

variable {I : Type}

def powers (r : I → ℝ) (t : ℝ) (i : I) := t ^ r i

theorem powers_cube {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    Cube (powers r t) :=
  fun i => ⟨Real.rpow_nonneg ht.1 _,Real.rpow_le_one ht.1 ht.2 (hr i)⟩

theorem powers_continuous {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) :
    Continuous (powers r) :=
  continuous_pi fun i => Real.continuous_rpow_const (hr i)

theorem powers_zero {r : I → ℝ} (hr : ∀ i, 0 < r i) :
    powers r 0 = 0 := funext fun i => Real.zero_rpow (hr i).ne'

namespace Law
variable (p : Law I)

def parameter (e : I → ℝ) (i : I) := p.root (e i)

theorem parameter_continuous : Continuous p.parameter :=
  continuous_pi fun i => p.root_continuous.comp (continuous_apply i)

theorem parameter_zero : p.parameter 0 = 0 := funext fun _ => p.root_zero

theorem infinite : p.space.Infinite := by
  obtain ⟨i,_⟩ := p.bound 0 (fun _ => le_rfl)
  let f := fun x : ℝ => flat (fun _ : I => x)
  have hf : InjOn f (Icc 0 1) :=
    fun _ _ _ _ h => congrArg (fun s : Signal I => s.1 i) h
  apply ((Icc_infinite (zero_lt_one' ℝ)).image hf).mono
  rintro _ ⟨x,hx,rfl⟩
  exact p.flat_mem fun _ => hx

variable [Fintype I]

def gaps (e : I → ℝ) : Set ℝ :=
  {a | ∃ x ∈ p.space, ∃ y ∈ p.space, p.Compatible e x y ∧ dist x y = a}

theorem attain {e : I → ℝ} (he : Cube e) :
    p.Compatible e (p.graph (p.parameter e)) (flat (p.parameter e)) ∧
    dist (p.graph (p.parameter e)) (flat (p.parameter e)) = p.diameter e := by
  have hz : Cube (p.parameter e) := p.root_cube he
  constructor
  · apply p.compatible_iff.mpr
    constructor
    · intro i
      change p.scale * dist (p.parameter e) (p.parameter e) ≤ e i
      rw [dist_self,mul_zero]
      exact (he i).1
    intro i
    change |p.g (p.parameter e) i - 0| ≤ e i
    rw [sub_zero,abs_of_nonneg (p.g_bounds hz i).1,g,parameter,p.root_pow (he i).1]
    exact min_le_right _ _
  · rw [p.across hz,dist_self,max_eq_right (p.form.range hz).1]
    rfl

/-- This also includes mixed budgets that require exact agreement on some blocks. -/
theorem greatest {e : I → ℝ} (he : Cube e) : IsGreatest (p.gaps e) (p.diameter e) := by
  have h := p.root_cube he
  refine ⟨⟨_,p.graph_mem h,_,p.flat_mem h,p.attain he⟩,?_⟩
  rintro _ ⟨x,hx,y,hy,k,rfl⟩
  exact p.upper he hx hy k

theorem injective : InjOn (fun x i => p.block i x) p.space := by
  intro x hx y hy h
  have hz : Cube (0 : I → ℝ) := fun _ => ⟨le_rfl,zero_le_one⟩
  have hm : p.Compatible 0 x y := by
    intro i
    have eq : p.block i x = p.block i y := congrFun h i
    rw [eq,dist_self]
    exact le_rfl
  have hd : p.diameter 0 = 0 := by
    change p.form.val (p.parameter 0) = 0
    rw [p.parameter_zero,Form.val_zero]
  exact dist_le_zero.mp ((p.upper hz hx hy hm).trans hd.le)

/-- Sharp at every positive scale and for arbitrary real exponents. -/
theorem exact_powers {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    IsGreatest (p.gaps (powers r t)) (t ^ p.rate r) := by
  rw [← p.value ht.1 ht.2]
  exact p.greatest (powers_cube hr ⟨ht.1.le,ht.2⟩)

/-- The paths are chosen once for the whole one-parameter family of budgets. -/
theorem paths {r : I → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ x y : ℝ → Signal I, Continuous x ∧ Continuous y ∧ x 0 = 0 ∧ y 0 = 0 ∧
      ∀ t ∈ Ioc (0:ℝ) 1, x t ∈ p.space ∧ y t ∈ p.space ∧
        p.Compatible (powers r t) (x t) (y t) ∧
        dist (x t) (y t) = t ^ p.rate r ∧
        IsGreatest (p.gaps (powers r t)) (dist (x t) (y t)) := by
  let z := p.parameter ∘ powers r
  have hr' := fun i => (hr i).le
  have hz : Continuous z := p.parameter_continuous.comp (powers_continuous hr')
  have ez : z 0 = 0 := by rw [show z 0 = p.parameter (powers r 0) from rfl,
    powers_zero hr,p.parameter_zero]
  refine ⟨p.graph ∘ z,flat ∘ z,p.graph_continuous.comp hz,flat_continuous.comp hz,
    ?_,?_,?_⟩
  · rw [Function.comp_apply,ez,p.graph_zero]
    rfl
  · rw [Function.comp_apply,ez]
    rfl
  intro t ht
  have he := powers_cube hr' (t := t) ⟨ht.1.le,ht.2⟩
  have h := p.root_cube he
  have a := p.attain he
  have eq : dist ((p.graph ∘ z) t) ((flat ∘ z) t) = t ^ p.rate r :=
    a.2.trans (p.value ht.1 ht.2 r)
  refine ⟨p.graph_mem h,p.flat_mem h,a.1,eq,?_⟩
  rw [eq]
  exact p.exact_powers hr' ht

end Law
assert_kernel_only Law.infinite
assert_kernel_only Law.greatest
assert_kernel_only Law.injective
assert_kernel_only Law.exact_powers
assert_kernel_only Law.paths
end
end TetraStereo.Combinatorics.Inverse
