import TetraStereo.Combinatorics.LeapInverseNecessary

/-!
# A classification of realizability for positive rational lattice formulas

A form with a common positive denominator is realizable as a sharp
two-point rate on every positive ray if and only if it is saturated.
Necessity allows arbitrary metric spaces with uniformly Lipschitz
blocks. Sufficiency gives an infinite compact subset in dimension
2m+1, m linear blocks of dimension m+1, and continuous maximizers.

The input is a proposed formula. Recognition of the rate of an arbitrary
semialgebraic instance by elimination is a separate question.
-/
namespace TetraStereo.Combinatorics.Inverse
open Set
noncomputable section

variable {I : Type}

/-- Existence in any metric observation model with uniformly Lipschitz blocks. -/
def Possible (α : (I → ℝ) → ℝ) :=
  ∃ (X Y : Type) (_ : MetricSpace X) (_ : MetricSpace Y) (K : Set X) (F : I → X → Y),
    BoundedBlocks K F ∧ ∀ r : I → ℝ, (∀ i, 0 < r i) → SharpAt K F r (α r)

namespace Form

variable (a : Form I) (d : ℕ)

def fraction (r : I → ℝ) := a.weight r / (d:ℝ)

theorem index (a : Form I) : Nonempty I := by
  induction a with
  | var i => exact ⟨i⟩
  | add _ _ ih _ | lo _ _ ih _ | hi _ _ ih _ => exact ih

theorem continuous_weight : Continuous fun r => a.weight r := by
  induction a with
  | var i => exact continuous_apply i
  | add _ _ ha hb => exact ha.add hb
  | lo _ _ ha hb => exact ha.min hb
  | hi _ _ ha hb => exact ha.max hb

theorem fraction_continuous : Continuous (a.fraction d) :=
  a.continuous_weight.div_const _

theorem weight_mono {r s : I → ℝ} (hrs : ∀ i, r i ≤ s i) :
    a.weight r ≤ a.weight s := by
  induction a with
  | var i => exact hrs i
  | add _ _ ha hb => exact add_le_add ha hb
  | lo _ _ ha hb => exact min_le_min ha hb
  | hi _ _ ha hb => exact max_le_max ha hb

theorem weight_mul (r : I → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    a.weight (fun i => c * r i) = c * a.weight r := by
  induction a with
  | var i => rfl
  | add _ _ ha hb => rw [weight,weight,ha,hb,mul_add]
  | lo _ _ ha hb => rw [weight,weight,ha,hb,mul_min_of_nonneg _ _ hc]
  | hi _ _ ha hb => rw [weight,weight,ha,hb,mul_max_of_nonneg _ _ hc]

theorem constant_rate {c : ℝ} (hc : 0 ≤ c) :
    a.fraction d (fun _ => c) = c * a.fraction d (fun _ => 1) := by
  have h := a.weight_mul (fun _ => 1) hc
  simp only [mul_one] at h
  rw [fraction,fraction,h,mul_div_assoc]

theorem extend_clip (h : Saturated (a.fraction d)) {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) :
    a.fraction d (fun i => max (r i) (a.fraction d r)) = a.fraction d r := by
  let w : ℝ → I → ℝ := fun t i => r i + t
  let f := a.fraction d
  have cw : Continuous w := continuous_pi fun i => continuous_const.add continuous_id
  have cf : Continuous f := a.fraction_continuous d
  have eq : EqOn (fun t => f fun i => max (w t i) (f (w t))) (fun t => f (w t))
      (Ioc (0:ℝ) 1) := by
    intro t ht
    exact h (w t) fun i => add_pos_of_nonneg_of_pos (hr i) ht.1
  have c : Continuous fun t i => max (w t i) (f (w t)) :=
    continuous_pi fun i => ((continuous_apply i).comp cw).max (cf.comp cw)
  have e := eq.closure (cf.comp c) (cf.comp cw)
  have ez : w 0 = r := funext fun i => add_zero (r i)
  have u := e (x := 0) (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl,zero_le_one⟩)
  simpa only [ez,f] using u

/-- Clipping alone forces the maximum bound. If the proposed rate
exceeded every coordinate, clipping would give a positive fixed
point on the diagonal, forcing unit slope on that diagonal. -/
theorem max_bound [Fintype I] (h : Saturated (a.fraction d))
    {r : I → ℝ} (hr : ∀ i, 0 ≤ r i) : ∃ i, a.fraction d r ≤ r i := by
  letI := a.index
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image r Finset.univ_nonempty
  refine ⟨i,?_⟩
  by_contra! hh
  have m : ∀ j, r j ≤ r i := fun j => hi j (Finset.mem_univ j)
  have pos := (hr i).trans_lt hh
  have eq := a.extend_clip d h hr
  have e : (fun j => max (r j) (a.fraction d r)) = (fun _ => a.fraction d r) :=
    funext fun j => max_eq_right ((m j).trans hh.le)
  rw [e,a.constant_rate d pos.le] at eq
  have one : a.fraction d (fun _ => 1) = 1 :=
    mul_left_cancel₀ pos.ne' (eq.trans (mul_one _).symm)
  have lower : a.fraction d r ≤ a.fraction d (fun _ => r i) :=
    div_le_div_of_nonneg_right (a.weight_mono m) (Nat.cast_nonneg _)
  rw [a.constant_rate d (hr i),one,mul_one] at lower
  exact hh.not_ge lower

def realize [Fintype I] (hd : 0 < d) (h : Saturated (a.fraction d)) : Law I where
  form := a
  d := d
  positive := hd
  bound := fun _ hr => a.max_bound d h hr
  clip := fun _ hr => (div_left_inj' (Nat.cast_pos.mpr hd : (0:ℝ) < d).ne').mp
    (a.extend_clip d h hr)

theorem possible_only (hd : 0 < d) (he : Possible (a.fraction d)) :
    Saturated (a.fraction d) := by
  obtain ⟨X,Y,mX,mY,K,F,hL,h⟩ := he
  letI := mX
  letI := mY
  exact necessary hL (fun _ hr => div_pos (a.pos hr) (Nat.cast_pos.mpr hd)) h

variable [Fintype I]

/-- Sharp rates for any Lipschitz model are possible precisely when
the single clipping identity holds on the open positive orthant. -/
theorem classification (hd : 0 < d) :
    Possible (a.fraction d) ↔ Saturated (a.fraction d) := by
  refine ⟨a.possible_only d hd,fun h => ?_⟩
  let p := a.realize d hd h
  exact ⟨Signal I,Block I,inferInstance,inferInstance,p.space,fun i x => p.block i x,
    p.blocks_bounded,fun _ hr => p.sharp hr⟩

/-- Strengthening the converse to an exact common model with paths. -/
theorem exact_realization (hd : 0 < d) (h : Saturated (a.fraction d)) :
    ∃ p : Law I, p.form = a ∧ p.d = d ∧
      IsCompact p.space ∧ p.space.Infinite ∧ InjOn (fun x i => p.block i x) p.space ∧
      (∀ e, Cube e → IsGreatest (p.gaps e) (p.diameter e)) ∧
      ∀ r : I → ℝ, (∀ i, 0 < r i) →
        ∃ x y : ℝ → Signal I, Continuous x ∧ Continuous y ∧ x 0 = 0 ∧ y 0 = 0 ∧
          ∀ t ∈ Ioc (0:ℝ) 1, x t ∈ p.space ∧ y t ∈ p.space ∧
            p.Compatible (powers r t) (x t) (y t) ∧
            dist (x t) (y t) = t ^ a.fraction d r ∧
            IsGreatest (p.gaps (powers r t)) (dist (x t) (y t)) := by
  let p := a.realize d hd h
  exact ⟨p,rfl,rfl,p.compact,p.infinite,p.injective,fun _ he => p.greatest he,
    fun _ hr => p.paths hr⟩

end Form
assert_kernel_only Form.extend_clip
assert_kernel_only Form.max_bound
assert_kernel_only Form.classification
assert_kernel_only Form.exact_realization
end
end TetraStereo.Combinatorics.Inverse
