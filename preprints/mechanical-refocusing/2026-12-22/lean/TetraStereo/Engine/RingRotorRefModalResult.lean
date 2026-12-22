import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefModalCalibrate

/-! # E5 for arbitrary symmetric backgrounds at order 4r+1 with one velocity input -/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1500000
noncomputable section
namespace TetraStereo.Engine.RingSaddle.Passage.Multi.Modal

open Set Filter Asymptotics Endpoint Refocus
open scoped Topology InnerProductSpace ContDiff

variable {ι X Y : Type} [Fintype ι] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [FiniteDimensional ℝ Y]
    {I K : ι → Finset ℝ} {e f : ι → ℝ → Bond X Y} {H P : X →L[ℝ] X}
    {J : ι → X →L[ℝ] Y} {L : Set ℝ} {t h : ℝ} {r n : ℕ}

def Measured (L : Set ℝ) (n : ℕ) (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y)
    (K : ι → Finset ℝ) (f : ι → ℝ → Bond X Y)
    (H P : X →L[ℝ] X) (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric) : Prop :=
  ∀ t ∈ L, One n (posMap (splitField I e H hh).complete |t|)
    (posMap (splitField K f P hp).complete |t|)

theorem measured (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (ho : observation (field I e H) L = observation (field K f P) L) (n : ℕ) :
    Measured L n I e K f H P hh hp := by
  intro t ht
  have a := splitField I e H hh
  have b := splitField K f P hp
  have ha : |t| ∈ AddSubgroup.closure L := by
    have hm := AddSubgroup.subset_closure ht
    rcases le_total 0 t with h₁|h₁
    · rwa [abs_of_nonneg h₁]
    · rw [abs_of_nonpos h₁]
      exact (AddSubgroup.closure L).neg_mem hm
  have hv := (a.generated_iff b.complete b.regular b.work).mp ho |t| (subset_closure ha)
  unfold posMap
  rw [hv]
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

/-- At most r scales per pair in each model. The strip has total order
4r+1. No common linearization, spectral separation or pair tests are assumed. -/
theorem two_sided (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) (hr : 1 ≤ r)
    (cap : ∀ i, (I i).card ≤ r ∧ (K i).card ≤ r)
    (rank : ∀ j < 2*r, RankAt J (near I e H) j) :
    observation (field I e H) L = observation (field K f P) L ↔
      Measured L (4*r) I e K f H P hh hp := by
  refine ⟨fun ho => measured hh hp ho _,fun hj => ?_⟩
  rw [show 4*r = 2*(2*r) by omega] at hj
  exact (certify he hf hh hp hl hn (by omega) rank hj (Or.inl fun i =>
    (Finset.card_union_le _ _).trans (by obtain ⟨a,b⟩ := cap i; omega))).1

/-- A single cap on the reference. The strip has total order 4r+3. -/
theorem one_sided (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    (hl : h ∈ L) (hn : h ≠ 0) (hr : 1 ≤ r)
    (cap : ∀ i, (I i).card ≤ r)
    (rank : ∀ j < 2*r+1, RankAt J (near I e H) j) :
    observation (field I e H) L = observation (field K f P) L ↔
      Measured L (4*r+2) I e K f H P hh hp := by
  refine ⟨fun ho => measured hh hp ho _,fun hj => ?_⟩
  rw [show 4*r+2 = 2*(2*r+1) by omega] at hj
  exact (certify he hf hh hp hl hn (by omega) rank hj (Or.inr ⟨r,rfl,cap⟩)).1

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- A basis-specific matrix with full column rank suffices. Orthogonality
and spanning are unnecessary. -/
theorem of_matrix {κ : Type} (j : ℕ) (v : κ → X) (w : κ → ℝ)
    (mode : ∀ i, H (v i) = w i • v i)
    (rank : ∀ c : ι → ℝ, (∀ a b, ∑ i, c i * entry j (J i) (v a) (v b) = 0) →
      ∀ i, c i = 0) : RankAt J H j :=
  fun c hc => rank c (fun a b => hc (v a) (v b) (w a) (w b) (mode a) (mode b))

assert_kernel_only measured
assert_kernel_only two_sided
assert_kernel_only one_sided
assert_kernel_only of_matrix
end TetraStereo.Engine.RingSaddle.Passage.Multi.Modal
end
