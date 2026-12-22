import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefLowerCount

/-!
# The worst-case minimum for the anchored two-value test

One fixed analytic harmonic force and one finite positive schedule
attain the bound at every starting point and every positive budget.
The result concerns the test in `sizes` and makes no assertion about
the number of samples needed by a different decision procedure.
-/
set_option autoImplicit false
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Refocus.Isolation

open Set
open scoped InnerProductSpace

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {n : ℕ}
  {k t : Fin n → ℝ} {B : ℝ}

/-- Cardinalities of samples preserving the anchored two-value test. -/
def sizes (F : X → X) (L : Set ℝ) (x : X) (B : ℝ) : Set ℕ :=
  {m | ∃ S : Finset X, (↑S : Set X) ⊆ cloud F L x B ∧ S.card = m ∧
    ∀ d : X, d ∈ missed F L ↔ ∃ a : ℝ, ∀ y ∈ S, ⟪d,y-x⟫_ℝ = 0 ∨ ⟪d,y-x⟫_ℝ = a}

theorem Isolates.lag_injective (r : Isolates k t) : Function.Injective t := by
  intro i j h
  by_contra ne
  have hc := r.returns i j ne
  rw [h] at hc
  exact r.active j (Real.sin_eq_zero_iff_cos_eq.mpr (Or.inl hc))

/-- Three available scalar velocities suffice to select two different
nonzero displacements, even when the segment is off centre. -/
theorem two_values (hb : 0 < B) {f : ℝ → ℝ} (hf : Function.Injective f) :
    ∃ u w : ℝ, u^2 / 2 ≤ B ∧ w^2 / 2 ≤ B ∧ f u ≠ 0 ∧ f w ≠ 0 ∧ f u ≠ f w := by
  let b := Real.sqrt B
  have hp : 0 < b := Real.sqrt_pos.mpr hb
  have hz : (0:ℝ)^2 / 2 ≤ B := by simpa using hb.le
  have hu : b^2 / 2 ≤ B := by rw [Real.sq_sqrt hb.le]; linarith
  have hw : (-b)^2 / 2 ≤ B := by rw [neg_sq]; exact hu
  have ne := hf.ne (show b ≠ -b by linarith)
  have nu := hf.ne hp.ne
  have nw := hf.ne (neg_neg_of_pos hp).ne'
  rcases eq_or_ne (f b) 0 with h|h
  · exact ⟨0,-b,hz,hw,fun e => nu (e.trans h.symm),fun e => ne (h.trans e.symm),nw⟩
  rcases eq_or_ne (f (-b)) 0 with g|g
  · exact ⟨0,b,hz,hu,fun e => nw (e.trans g.symm),h,nu⟩
  exact ⟨b,-b,hu,hw,h,g,ne⟩

variable [FiniteDimensional ℝ X]

theorem Isolates.pair (r : Isolates k t) (E : OrthonormalBasis (Fin n) ℝ X)
    (x : X) (hb : 0 < B) (i : Fin n) :
    ∃ y z : X, y ∈ cloud (force E k) (range t) x B ∧ z ∈ cloud (force E k) (range t) x B ∧
      ⟪E i,y-x⟫_ℝ ≠ 0 ∧ ⟪E i,z-x⟫_ℝ ≠ 0 ∧ y ≠ z := by
  let f := offset E k t i x
  let point := fun u => x + f u • E i
  have hp (u : ℝ) (hu : u^2 / 2 ≤ B) : point u ∈ cloud (force E k) (range t) x B :=
    r.cloud_iff.mpr ⟨i,u,hu,add_sub_cancel_left _ _⟩
  have he (u : ℝ) : ⟪E i,point u - x⟫_ℝ = f u := by
    rw [show point u = x + f u • E i from rfl,add_sub_cancel_left,
      real_inner_smul_right,E.inner_eq_one,mul_one]
  obtain ⟨u,w,hu,hw,h,g,ne⟩ := two_values hb (r.offset_injective E i x)
  refine ⟨point u,point w,hp u hu,hp w hw,by rw [he]; exact h,by rw [he]; exact g,?_⟩
  intro eq
  apply ne
  change f u = f w
  rw [← he u,← he w,eq]

theorem Isolates.minimum (r : Isolates k t) (E : OrthonormalBasis (Fin n) ℝ X)
    (x : X) (hb : 0 < B) : IsLeast (sizes (force E k) (range t) x B) (2 * n) := by
  classical
  constructor
  · choose y z hy hz py pz hne using r.pair E x hb
    let Y := Finset.univ.image y
    let Z := Finset.univ.image z
    have hs (w : X) (hw : w ∈ Y ∪ Z) : w ∈ cloud (force E k) (range t) x B := by
      rcases Finset.mem_union.mp hw with h|h
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact hy i
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
        exact hz i
    have hp (i : Fin n) : 1 < (points E x (Y ∪ Z) i).card := by
      have h₁ : y i ∈ Y := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      have h₂ : z i ∈ Z := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      exact Finset.one_lt_card.mpr
        ⟨y i,Finset.mem_filter.mpr ⟨Finset.mem_union_left Z h₁,py i⟩,
          z i,Finset.mem_filter.mpr ⟨Finset.mem_union_right Y h₂,pz i⟩,hne i⟩
    refine ⟨Y ∪ Z,fun w hw => hs w hw,le_antisymm ?_ (r.count hs hp),(r.exact_iff hs).mpr hp⟩
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add
      (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
  · rintro _ ⟨S,hs,rfl,h⟩
    have sub : ∀ y ∈ S, y ∈ cloud (force E k) (range t) x B := fun _ hy => hs hy
    exact r.count sub ((r.exact_iff sub).mp h)

/-- A single instance for all starting points and all positive budgets. -/
theorem sharp_basis (E : OrthonormalBasis (Fin n) ℝ X) (hn : 0 < n) :
    ∃ (A : X →L[ℝ] X) (L : Set ℝ), Split A (quadratic A) A 0 ∧ AnalyticOnNhd ℝ A univ ∧
      L.Finite ∧ L.ncard = n ∧ L.Nonempty ∧ (∀ s ∈ L, 0 < s) ∧ missed A L = {0} ∧
      ∀ x : X, ∀ B : ℝ, 0 < B → IsLeast (sizes A L x B) (2 * n) := by
  have r := prime_schedule n
  refine ⟨force E frequency,range (lag (n := n)),harmonic_split E frequency,analytic E frequency,
    finite_range _,?_,⟨_,mem_range_self (⟨0,hn⟩ : Fin n)⟩,?_,r.missed_eq E,
    fun x _ hb => r.minimum E x hb⟩
  · rw [ncard_range_of_injective r.lag_injective,Nat.card_eq_fintype_card,Fintype.card_fin]
  · rintro _ ⟨i,rfl⟩
    exact r.lag i

/-- In every positive dimension, exactness of this particular sample
test can require twice the dimension, even with no missed directions. -/
theorem sharp (n : ℕ) (hn : 0 < n) :
    ∃ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (L : Set ℝ),
      Split A (quadratic A) A 0 ∧ AnalyticOnNhd ℝ A univ ∧ L.Finite ∧ L.ncard = n ∧
      L.Nonempty ∧ (∀ s ∈ L, 0 < s) ∧ missed A L = {0} ∧
      ∀ x, ∀ B : ℝ, 0 < B → IsLeast (sizes A L x B) (2 * n) :=
  sharp_basis (EuclideanSpace.basisFun (Fin n) ℝ) hn

assert_kernel_only Isolates.lag_injective
assert_kernel_only two_values
assert_kernel_only Isolates.pair
assert_kernel_only Isolates.minimum
assert_kernel_only sharp_basis
assert_kernel_only sharp

end TetraStereo.Engine.RingSaddle.Passage.Refocus.Isolation
end
