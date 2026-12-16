import TetraStereo.Combinatorics.InteriorHull

/-! # Ratios determine all coordinates relative to an enclosing simplex

If multiplication by the ratios takes centered readings to affine readings,
the barycentric coordinates of each remaining point are proportional to
the center weights divided by the corresponding ratio differences.
-/
namespace Zakharov.Interior
open Finset Submodule Module
open scoped Classical
variable {ι : Type} [Fintype ι] {X : ι → V} {q : V} {t : ι → ℝ}
  {S : Finset ι} {a : ↥S → ℝ}

def Action (X : ι → V) (q : V) (t : ι → ℝ) : Prop :=
  ∀ k, ∃ b : V, ∀ i, t i * (X i k - q k) = ∑ j, b j * X i j

def Frame (X : ι → V) (S : Finset ι) : Prop :=
  LinearIndependent ℝ (fun i : ↥S => X i.val)

omit [Fintype ι] in
theorem Frame.coordinates (hf : Frame X S) (size : S.card = 5) (x : V) :
    ∃ w : ↥S → ℝ, ∑ i, w i • X i.val = x := by
  let Y (i : ↥S) := X i.val
  have span : Submodule.span ℝ (Set.range Y) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card (show LinearIndependent ℝ Y from hf),Fintype.card_coe,size,
      finrank_fintype_fun_eq_card,Fintype.card_option,Fintype.card_fin]
  exact (mem_span_range_iff_exists_fun ℝ).mp
    (show x ∈ Submodule.span ℝ (Set.range Y) by rw [span]; trivial)

omit [Fintype ι] in
theorem Action.center (act : Action X q t) (hx : ∀ i, X i none = 1)
    {j : ι} {w : ↥S → ℝ} (rep : ∑ i, w i • X i.val = X j) :
    ∑ i, (w i * (t i.val - t j)) • X i.val =
      (∑ i, w i * (t i.val - t j)) • q := by
  have mass : ∑ i, w i = 1 := by simpa [sum_apply,hx] using congrFun rep none
  have reading (k) : ∑ i, w i * X i.val k = X j k := by
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun rep k
  funext k
  obtain ⟨b,hb⟩ := act k
  have m : ∑ i, w i * (t i.val * (X i.val k - q k)) = t j * (X j k - q k) := by
    simp only [hb,mul_sum,mul_left_comm (w _) (b _)]
    rw [sum_comm]
    simp only [←mul_sum,reading]
  have zero : ∑ i, w i * (t i.val - t j) * (X i.val k - q k) = 0 := by
    have eq (i : ↥S) : w i * (t i.val - t j) * (X i.val k - q k) =
        w i * (t i.val * (X i.val k - q k)) - t j * (w i * X i.val k - w i * q k) := by ring
    simp only [eq,sum_sub_distrib,m,←mul_sum,←sum_mul,reading,mass,one_mul,sub_self]
  simp only [mul_sub,sum_sub_distrib,←sum_mul,sub_eq_zero] at zero
  simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,mul_sub,sum_sub_distrib,←sum_mul] using zero

omit [Fintype ι] in
theorem Action.ratio (act : Action X q t) (hx : ∀ i, X i none = 1)
    (inj : Function.Injective t) (hf : Frame X S) (size : S.card = 5)
    (ha : ∑ i, a i • X i.val = q) (j : ι) (hj : j ∉ S) :
    ∃ c : ℝ, c ≠ 0 ∧ ∑ i, (c * a i / (t i.val - t j)) • X i.val = X j := by
  obtain ⟨w,hw⟩ := hf.coordinates size (X j)
  let c := ∑ i, w i * (t i.val - t j)
  have hz : ∑ i, (w i * (t i.val - t j) - c * a i) • X i.val = 0 := by
    simp only [sub_smul,mul_smul c,sum_sub_distrib,←smul_sum,ha]
    exact sub_eq_zero.mpr (act.center hx hw)
  have coef (i : ↥S) : c * a i / (t i.val - t j) = w i := by
    have nz := sub_ne_zero.mpr (inj.ne (show i.val ≠ j from fun e => hj (e ▸ i.property)))
    apply (div_eq_iff nz).mpr
    exact (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hf _ hz i)).symm
  refine ⟨c,?_,by simpa only [coef] using hw⟩
  intro ec
  have vanish (i) : w i = 0 := by simpa [ec] using (coef i).symm
  have one : ∑ i, w i = 1 := by simpa [sum_apply,hx] using congrFun hw none
  simp [vanish] at one

assert_kernel_only Action.center
assert_kernel_only Action.ratio
end Zakharov.Interior
