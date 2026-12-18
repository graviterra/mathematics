import TetraStereo.Combinatorics.ZakharovSixReadings
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Promoting a global affine reading to a rational coordinate

Given a rational-valued affine reading with nonzero height covector, append
its values to the projection. A relation vanishing on the new projection
has height contribution in the kernel of that covector. We use coordinates
on this kernel to remove one height and transport every local test.
-/

noncomputable section
namespace Zakharov.Six

variable {K : Type*} [Field K] {n h d : ℕ}

/-- A nonzero height covector leaves exactly d independent directions.
The two linear maps recover the original vector on its kernel. -/
theorem kernel_coordinates (g : Module.Dual K (Fin (d+1) → K)) (hg : g ≠ 0) :
    ∃ (P : (Fin (d+1) → K) →ₗ[K] (Fin d → K))
      (Q : (Fin d → K) →ₗ[K] (Fin (d+1) → K)),
      ∀ y, g y = 0 → Q (P y) = y := by
  have ho : Function.Surjective g := by
    obtain ⟨v, hv⟩ : ∃ v, g v ≠ 0 := by
      by_contra! he
      exact hg (LinearMap.ext he)
    exact fun a => ⟨(a / g v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  have hd : Module.finrank K (LinearMap.ker g) = Module.finrank K (Fin d → K) := by
    have hr := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr ho, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at hr
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  let e := LinearEquiv.ofFinrankEq _ _ hd
  obtain ⟨P, hP⟩ := e.toLinearMap.exists_extend
  refine ⟨P, (LinearMap.ker g).subtype.comp e.symm.toLinearMap, fun y hy => ?_⟩
  let z : LinearMap.ker g := ⟨y, hy⟩
  have hz : P y = e z := LinearMap.congr_fun hP z
  change (e.symm (P y) : Fin (d+1) → K) = y
  rw [hz, e.symm_apply_apply]

variable [CharZero K] {ι : Type} [Fintype ι]
variable {X : ι → Fin h → ℚ} {Y : ι → Fin (d+1) → K}

/-- New projection with the promoted reading as coordinate zero. -/
def augmented (X : ι → Fin h → ℚ) (r : ι → ℚ) (i : ι) : Fin (h+1) → ℚ :=
  Fin.cons (r i) (X i)

theorem augmented_weight {r : ι → ℚ} {e : ι → ℚ}
    (he : weight (augmented X r) e = 0) :
    weight X e = 0 ∧ ∑ i, e i * r i = 0 := by
  constructor
  · ext j
    simpa [weight, augmented] using congrFun he j.succ
  · simpa [weight, augmented] using congrFun he 0

/-- Dropping a height by a linear map commutes with each rational sum. -/
theorem weight_linear {E F : Type} (P : (E → K) →ₗ[K] (F → K)) (Z : ι → E → K)
    (e : ι → ℚ) : weight (P ∘ Z) e = P (weight Z e) := by
  rw [weight_eq_sum, weight_eq_sum]
  change _ = (P.restrictScalars ℚ) _
  rw [map_sum]
  simp [map_smul]

/-- The rational row r can be used as a projected coordinate on the
whole configuration. No independence hypothesis on the old projection
or affine dimension hypothesis on Y is required. -/
theorem promote_affine (adm : Admissible X Y) {r : ι → ℚ} {c : K}
    {a : (Fin h → ℚ) →ₗ[ℚ] K} {g : Module.Dual K (Fin (d+1) → K)}
    (hg : g ≠ 0) (hr : ∀ i, (r i : K) = c + a (X i) + g (Y i)) :
    ∃ Y' : ι → Fin d → K, Admissible (augmented X r) Y' := by
  obtain ⟨P, Q, hQ⟩ := kernel_coordinates g hg
  have transfer {s : Finset ι} {e : ι → ℚ} (he : OnBase (augmented X r) s e) :
      OnBase X s e ∧ Q (weight (P ∘ Y) e) = weight Y e := by
    obtain ⟨hx, hz⟩ := augmented_weight he.2.2
    have hd : OnBase X s e := ⟨he.1, he.2.1, hx⟩
    refine ⟨hd, ?_⟩
    rw [weight_linear]
    apply hQ
    rw [eval_affine (fun i _ => hr i) hd, hz, Rat.cast_zero]
  refine ⟨P ∘ Y, Local.admissible ?_⟩
  intro w hw
  obtain ⟨hs, ht⟩ := transfer (delta_base w _ hw)
  obtain ⟨f, hf, hn⟩ := adm.localTest w hs.2.2
  refine ⟨f.comp Q, fun e he => ?_, ?_⟩
  · obtain ⟨hx, hz⟩ := transfer he
    rw [LinearMap.comp_apply, hz]
    exact hf e hx
  rw [LinearMap.comp_apply, ht]
  exact hn

/-- A full active support witnesses a row that can be promoted.
Its separating comparison no longer survives in the new projection. -/
theorem promote_separating (adm : Admissible X Y) (w : Comparison ι)
    (hu : used w = Finset.univ) (hw : weight X (delta w) = 0) :
    ∃ (r : ι → ℚ) (Y' : ι → Fin d → K),
      Admissible (augmented X r) Y' ∧ weight (augmented X r) (delta w) ≠ 0 := by
  obtain ⟨r, c, a, g, he, hn⟩ := adm w
  have hg : g ≠ 0 := by
    have hh := eval_affine he (delta_base w X hw)
    intro hz
    rw [hz, LinearMap.zero_apply] at hh
    exact hn (by exact_mod_cast hh.symm)
  rw [hu] at he
  obtain ⟨Y', hy⟩ := promote_affine adm hg (fun i => he i (Finset.mem_univ i))
  exact ⟨r, Y', hy, fun hz => hn (augmented_weight hz).2⟩

/-- Promote one rational reading, keeping the total dimension and every
label. This works for all h and d, including d = 0. -/
theorem promote {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (d+1) → K}
    (adm : Admissible X Y) (hu : Active X Finset.univ) :
    ∃ (X' : Fin n → Fin (h+1) → ℚ) (Y' : Fin n → Fin d → K), Admissible X' Y' := by
  obtain ⟨w, hw, he⟩ := hu
  obtain ⟨r, Y', hy, _⟩ := promote_separating adm w hw he
  exact ⟨augmented X r, Y', hy⟩

/-- More generally, an arbitrary nonzero covector rational on all
projected relations suffices. The reading can vanish on every relation.
In that case promotion still removes a height direction. -/
theorem promote_reading (adm : Admissible X Y)
    {g : Module.Dual K (Fin (d+1) → K)} (hg : g ≠ 0)
    (hr : ∀ e, OnBase X Finset.univ e → ∃ q : ℚ, g (weight Y e) = (q : K)) :
    ∃ (r : ι → ℚ) (Y' : ι → Fin d → K), Admissible (augmented X r) Y' := by
  have hh (e) (he : OnBase X Finset.univ e) :
      ∃ q : ℚ, combine (g ∘ Y) e = (q : K) := by
    obtain ⟨q, hq⟩ := hr e he
    refine ⟨q, ?_⟩
    change (g.restrictScalars ℚ) (weight Y e) = (q : K) at hq
    simpa only [combine_apply, weight_eq_sum, map_sum, map_smul,
      LinearMap.restrictScalars_apply, Function.comp_apply] using hq
  obtain ⟨C, hc⟩ := correction hh
  choose r hrow using fun i => hc i (Finset.mem_univ i)
  let a := -(C.comp (LinearMap.inr ℚ ℚ (Fin h → ℚ)))
  refine ⟨r, promote_affine adm (c := -C (1,0)) (a := a) hg ?_⟩
  intro i
  have he : C (1, X i) = C (1,0) + C (0,X i) := by rw [← map_add]; simp
  rw [← hrow i, he]
  change g (Y i) - _ = -C (1,0) + -C (0,X i) + _
  ring

/-- In a maximal projection, every global reading has zero height
covector. This is the no-common-reading condition used in descent. -/
theorem maximal_no_reading {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (d+1) → K}
    (adm : Admissible X Y)
    (maximal : ¬ ∃ (X' : Fin n → Fin (h+1) → ℚ) (Y' : Fin n → Fin d → K),
      Admissible X' Y')
    {g : Module.Dual K (Fin (d+1) → K)}
    (hr : ∀ e, OnBase X Finset.univ e → ∃ q : ℚ, g (weight Y e) = (q : K)) :
    g = 0 := by
  by_contra hg
  obtain ⟨r, Y', hy⟩ := promote_reading adm hg hr
  exact maximal ⟨augmented X r, Y', hy⟩

end Zakharov.Six
