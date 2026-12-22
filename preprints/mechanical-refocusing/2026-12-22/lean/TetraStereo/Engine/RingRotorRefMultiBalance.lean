import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMulti

/-! # Identification from the number of excess atoms after cancellation -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I : ι → Finset ℝ} {e : ι → ℝ → Bond X Y} {H : X →L[ℝ] X}
    {K : ι → Finset ℝ} {f : ι → ℝ → Bond X Y} {P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y}


/-- Extend the mass by zero outside each finite support. -/
def mass (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y) (i : ι) (u : ℝ) :=
  if u ∈ I i then weight (e i u) else 0

/-- Count only atoms where the reference puts strictly more mass. -/
def excess (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y)
    (K : ι → Finset ℝ) (f : ι → ℝ → Bond X Y) (i : ι) :=
  (I i).filter fun u => mass K f i u < mass I e i u

def Same (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y)
    (K : ι → Finset ℝ) (f : ι → ℝ → Bond X Y) : Prop :=
  I = K ∧ ∀ i, ∀ u ∈ I i, weight (e i u) = weight (f i u)

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem mass_pos (i : ι) (u : ℝ) : 0 < mass I e i u ↔ u ∈ I i := by
  by_cases hu : u ∈ I i <;> simp [mass,hu,weight_pos]

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem mass_ge (i : ι) (u : ℝ) : 0 ≤ mass I e i u := by
  by_cases hu : u ∈ I i
  · exact ((mass_pos i u).mpr hu).le
  · simp [mass,hu]


omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem padded (e : ι → ℝ → Bond X Y) (i : ι) (s : Finset ℝ) (hs : I i ⊆ s) (j : ℕ) :
    ScaleMoments.moment s (mass I e i) j = mom I e i j := by
  unfold mom ScaleMoments.moment
  refine (Finset.sum_subset hs (f := fun u => mass I e i u * u^j) ?_).symm.trans ?_
  · intro u _ hu
    simp [mass, hu]
  · exact Finset.sum_congr rfl fun u hu => by simp [mass, hu]

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem balance {r : ℕ} {i : ι} (hr : (excess I e K f i).card ≤ r)
    (hm : ∀ j < 2*r, mom I e i j = mom K f i j) :
    (∀ u, mass I e i u = mass K f i u) ∨ mom I e i (2*r) < mom K f i (2*r) := by
  let s := I i ∪ K i
  let t := excess I e K f i
  let w := fun u => mass K f i u - mass I e i u
  have ht : t ⊆ s := (Finset.filter_subset _ _).trans (Finset.subset_union_left)
  have hp (u : ℝ) (_ : u ∈ s) (hu : u ∉ t) : 0 ≤ w u := by
    refine sub_nonneg.mpr (le_of_not_gt fun a => ?_)
    exact hu (Finset.mem_filter.mpr ⟨(mass_pos i u).mp (lt_of_le_of_lt (mass_ge i u) a),a⟩)
  have eq (j : ℕ) : ScaleMoments.moment s w j = mom K f i j - mom I e i j := by
    rw [← padded f i s Finset.subset_union_right,← padded e i s Finset.subset_union_left]
    simp only [ScaleMoments.moment, w, sub_mul, Finset.sum_sub_distrib]
  by_cases h : mom I e i (2*r) < mom K f i (2*r)
  · exact Or.inr h
  · left
    push_neg at h
    change t.card ≤ r at hr
    have hz (j : ℕ) (hj : j < 2*t.card) : ScaleMoments.moment s w j = 0 := by
      rw [eq,hm _ (by omega), sub_self]
    have hl : ScaleMoments.moment s w (2*t.card) ≤ 0 := by
      rw [eq]
      rcases hr.eq_or_lt with a|a
      · rw [a]
        exact sub_nonpos.mpr h
      · rw [hm _ (by omega),sub_self]
    intro u
    by_cases hu : u ∈ s
    · exact (sub_eq_zero.mp (ScaleMoments.recover s t ht w hp hz hl u hu)).symm
    · simp only [s,Finset.mem_union,not_or] at hu
      simp [mass,hu.1,hu.2]


omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem equal_mom {i : ι} (a : ∀ u, mass I e i u = mass K f i u) (j : ℕ) :
    mom I e i j = mom K f i j := by
  rw [← padded f i (I i ∪ K i) Finset.subset_union_right,
    ← padded e i (I i ∪ K i) Finset.subset_union_left,funext a]

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem same_of_mass (a : ∀ i u, mass I e i u = mass K f i u) : Same I e K f := by
  have he : I = K := by
    funext i
    ext u
    rw [← mass_pos (e := e),a, mass_pos]
  subst K
  exact ⟨rfl,fun i u hu => by simpa [mass,hu] using a i u⟩

assert_kernel_only balance
assert_kernel_only same_of_mass
end TetraStereo.Engine.RingSaddle.Passage.Multi
end

