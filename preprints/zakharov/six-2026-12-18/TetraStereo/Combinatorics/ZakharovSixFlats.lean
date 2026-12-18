import TetraStereo.Combinatorics.ZakharovSixPack

/-!
# Hereditary section bounds

Apply lower-dimensional stabilization to any chart on a subarray which
recovers the original points by an affine map. The points and chart can
both be chosen after passing to the prime limit field.
-/

namespace Zakharov.Six
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {n h k m d r : ℕ}

private theorem in_used {ι : Type} {w : Comparison ι} {i : ι} (hi : i ∈ used w) :
    ∃ j, w.left j = i := by
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
  exact ⟨j,hj⟩

private theorem left_used {ι : Type} (w : Comparison ι) (j) : w.left j ∈ used w :=
  Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

/-- A subset inherits every comparison test. -/
theorem Admissible.restrict {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin k → K}
    (ha : Admissible X Y) (e : Fin m ↪ Fin n) : Admissible (X ∘ e) (Y ∘ e) := by
  intro w
  let v : Comparison (Fin n) := {
    len := w.len
    left := e ∘ w.left
    mixed := by
      obtain ⟨i,j,h⟩ := w.mixed
      exact ⟨i,j,fun hh => h (e.injective hh)⟩
    terms := w.terms
    right := e ∘ w.right
    support := by
      intro j
      obtain ⟨i,hi⟩ := w.support j
      exact ⟨i,congrArg e hi⟩
    coeff := w.coeff
    mass := w.mass }
  obtain ⟨b,c,a,g,hb,ne⟩ := ha v
  refine ⟨b ∘ e,c,a,g,fun i hi => hb (e i) ?_,?_⟩
  · obtain ⟨j,rfl⟩ := in_used hi
    exact left_used v j
  · rw [delta_sum] at ne ⊢
    exact ne

theorem Plain.chart {Y : Fin n → Fin r → K} (ha : Plain Y)
    (e : Fin m ↪ Fin n) (Z : Fin m → Fin d → K)
    (c : Fin r → K) (A : (Fin d → K) →ₗ[K] (Fin r → K))
    (recover : ∀ i, Y (e i) = c + A (Z i)) : Plain Z := by
  intro w
  obtain ⟨b,t,a,g,hb,ne⟩ := Admissible.restrict ha e w
  refine ⟨b,t + g c,0,g.comp A,fun i hi => ?_,ne⟩
  have h := hb i hi
  simp only [Function.comp_apply, map_zero, add_zero, recover, map_add] at h
  rw [h, LinearMap.zero_apply, add_zero, LinearMap.comp_apply, add_assoc]

namespace PrimeModel
variable (M : PrimeModel K)
include M

theorem flat_bound {Y : Fin n → Fin r → K} (ha : Plain Y) (st : Stable d)
    (e : Fin m ↪ Fin n) (Z : Fin m → Fin d → K)
    (c : Fin r → K) (A : (Fin d → K) →ₗ[K] (Fin r → K))
    (recover : ∀ i, Y (e i) = c + A (Z i)) : m ≤ L d :=
  M.bound_plain st (ha.chart e Z c A recover)

/-- Projected sites on an affine d-flat still have k free heights. -/
theorem projected_bound {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin k → K}
    (ha : Admissible X Y) (st : Stable (d+k))
    (e : Fin m ↪ Fin n) (B : Fin m → Fin d → ℚ)
    (c : Fin h → ℚ) (A : (Fin d → ℚ) →ₗ[ℚ] (Fin h → ℚ))
    (recover : ∀ i, X (e i) = c + A (B i)) : m ≤ L (d+k) := by
  apply M.bound_admissible (X := B) (Y := Y ∘ e) st
  intro w
  obtain ⟨b,t,a,g,hb,ne⟩ := ha.restrict e w
  refine ⟨b,t + a c,a.comp A,g,fun i hi => ?_,ne⟩
  rw [hb i hi, Function.comp_apply, recover, map_add, LinearMap.comp_apply, ← add_assoc]

theorem site_bound {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin k → K}
    (ha : Admissible X Y) (st : Stable k)
    (e : Fin m ↪ Fin n) (c : Fin h → ℚ) (site : ∀ i, X (e i) = c) : m ≤ L k := by
  apply M.bound_plain (Y := Y ∘ e) st
  intro w
  obtain ⟨b,t,a,g,hb,ne⟩ := ha.restrict e w
  refine ⟨b,t + a c,0,g,fun i hi => ?_,ne⟩
  rw [hb i hi, Function.comp_apply, site, LinearMap.zero_apply, add_zero]

end PrimeModel
end Zakharov.Six
