import TetraStereo.KernelOnly
import TetraStereo.Engine.RingRotorRefMultiResult

/-! # Position order depends on changes in the sign of the mass discrepancy -/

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


open ScaleMoments

/-- Root lists can contain repetitions and may meet the support itself. -/
def signed (u : ℝ) (t : List ℝ) := (t.map (fun a => u-a)).prod

theorem sign_test (s : Finset ℝ) (w : ℝ → ℝ) (t : List ℝ)
    (hc : ∀ u ∈ s, 0 ≤ w u * signed u t)
    (hm : ∀ j < t.length, moment s w j = 0) (hl : moment s w t.length ≤ 0) :
    ∀ u ∈ s, w u = 0 := by
  induction t generalizing w with
  | nil =>
    simp only [signed,List.map_nil,List.prod_nil,mul_one] at hc
    simp only [moment,List.length_nil,pow_zero,mul_one] at hl
    exact (Finset.sum_eq_zero_iff_of_nonneg hc).mp (le_antisymm hl (Finset.sum_nonneg hc))
  | cons a t ih =>
    rw [List.length_cons] at hm hl
    let v (u : ℝ) := w u * (u-a)
    have h (j : ℕ) (hj : j ≤ t.length) : moment s v j = moment s w (j+1) := by
      have eq : moment s v j = moment s w (j+1) - a * moment s w j := by
        unfold moment v
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun u _ => by ring
      rw [eq,hm j (by omega),mul_zero,sub_zero]
    have hz : ∀ u ∈ s, v u = 0 := by
      apply ih v
      · intro u hu
        simpa only [signed,List.map_cons,List.prod_cons,v,mul_assoc] using hc u hu
      · intro j hj
        rw [h j hj.le,hm _ (by omega)]
      · rwa [h _ le_rfl]
    have away (u : ℝ) (hu : u ∈ s) (hne : u ≠ a) : w u = 0 :=
      (mul_eq_zero.mp (hz u hu)).resolve_right (sub_ne_zero.mpr hne)
    intro u hu
    by_cases e : u = a
    · subst u
      have h0 := hm 0 (by omega)
      simp only [moment,pow_zero,mul_one] at h0
      rwa [Finset.sum_eq_single_of_mem a hu away] at h0
    exact away u hu e


/-- A degree n monic polynomial on each pair signs rival minus reference.
Zero values are allowed, including at shared atoms. -/
def SignedBy (I : ι → Finset ℝ) (e : ι → ℝ → Bond X Y)
    (K : ι → Finset ℝ) (f : ι → ℝ → Bond X Y) (n : ℕ) : Prop :=
  ∀ i, ∃ t : List ℝ, t.length = n ∧
    ∀ u ∈ I i ∪ K i, 0 ≤ (mass K f i u - mass I e i u) * signed u t

omit [Fintype ι] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
theorem SignedBy.oriented {n : ℕ} (hc : SignedBy I e K f n) : Oriented I e K f n := by
  intro i hm
  obtain ⟨t,rfl,hc'⟩ := hc i
  let s := I i ∪ K i
  let w := fun u => mass K f i u - mass I e i u
  have eq (j : ℕ) : moment s w j = mom K f i j - mom I e i j := by
    rw [← padded f i s Finset.subset_union_right,← padded e i s Finset.subset_union_left]
    simp only [moment, w, sub_mul, Finset.sum_sub_distrib]
  by_cases h : mom I e i t.length < mom K f i t.length
  · exact Or.inr h
  left
  have hz := sign_test s w t hc' (fun j hj => by rw [eq,hm j hj,sub_self])
    (by rw [eq]; exact sub_nonpos.mpr (not_lt.mp h))
  intro u
  by_cases hu : u ∈ s
  · exact (sub_eq_zero.mp (hz u hu)).symm
  simp only [s,Finset.mem_union,not_or] at hu
  simp [mass,hu.1,hu.2]

theorem positions_signed [Nontrivial Y] (p : PairTests J)
    (he : Valid J I e) (hf : Valid J K f)
    (hh : H.toLinearMap.IsSymmetric) (hp : P.toLinearMap.IsSymmetric)
    {t₀ : ℝ} {L : Set ℝ} (hl : t₀ ∈ L) (hn : t₀ ≠ 0) {n : ℕ} (hc : SignedBy I e K f n) :
    observation (field I e H) L = observation (field K f P) L ↔
      ∀ t ∈ L, SamePositionsOrder (2*n)
        (posMap (splitField I e H hh).complete |t|) (posMap (splitField K f P hp).complete |t|) :=
  ⟨fun ho => induced hh hp ho _,fun hj => (certifyCore p he hf hh hp hl hn hc.oriented hj).1⟩

assert_kernel_only sign_test
assert_kernel_only SignedBy.oriented
assert_kernel_only positions_signed
end TetraStereo.Engine.RingSaddle.Passage.Multi
end

