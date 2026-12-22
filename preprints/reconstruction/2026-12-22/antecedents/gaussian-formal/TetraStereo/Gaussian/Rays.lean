import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter Topology MeasureTheory
noncomputable section
namespace Gaussian.Rays

/- The lattice is the finite-index interval above a fixed bottom at the given scale.
   A primitive summand can be joined with that bottom before the calculation. -/
variable {M : Type*} [Lattice M]

structure Index (M : Type*) [Lattice M] where
  val : M → ℝ
  mono : Monotone val
  modular : ∀ x y, val (x ⊔ y) + val (x ⊓ y) = val x + val y

def inc (v : Index M) (x y : M) := v.val (x ⊔ y) - v.val y

lemma inc_eq (v : Index M) (x y : M) :
    inc v x y = v.val x - v.val (x ⊓ y) := by
  unfold inc
  linarith [v.modular x y]

lemma inc_anti (v : Index M) (x : M) {y z : M} (h : y ≤ z) :
    inc v x z ≤ inc v x y := by
  rw [inc_eq, inc_eq]
  exact sub_le_sub_left (v.mono (inf_le_inf_left x h)) _

/-- The two columns are the joins of actual specialized sums and of their
pure saturations. At a new level r ≤ p, the previous pure join b contains
the intersection of p with the preceding cap c. The term over c is a
single truncated pair comparison, independent of the earlier layers. -/
inductive Levels (v : Index M) : (ℝ → M) → (ℝ → M) → ℝ → Prop
| base (a : ℝ → M) (h : ℝ) (init : ∀ t > 0, v.val (a t) = t * h) :
    Levels v a a h
| next {a b : ℝ → M} {h : ℝ} (prev : Levels v a b h)
    (r p c : ℝ → M) (w : ℝ)
    (sat : ∀ t > 0, r t ≤ p t) (bound : ∀ t > 0, b t ≤ c t)
    (pure : ∀ t > 0, p t ⊓ c t ≤ b t)
    (size : ∀ t > 0, inc v (p t) (c t) = t * w)
    (pair : Tendsto (fun t => inc v (r t) (c t) / t) atTop (𝓝 w)) :
    Levels v (fun t => r t ⊔ a t) (fun t => p t ⊔ b t) (h + w)

/-- The pure index is exact. The actual index has the same linear growth. -/
theorem levels_limit {v : Index M} {a b : ℝ → M} {h : ℝ} (l : Levels v a b h) :
    (∀ t > 0, a t ≤ b t ∧ v.val (b t) = t * h) ∧
      Tendsto (fun t => v.val (a t) / t) atTop (𝓝 h) := by
  induction l with
  | base a h init =>
    refine ⟨fun t ht => ⟨le_rfl, init t ht⟩, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [init t ht, mul_comm t h, mul_div_cancel_right₀ _ ht.ne']
  | @next a b h _ r p c w sat bound pure size pair ih =>
    have exactStep : ∀ t > 0, r t ⊔ a t ≤ p t ⊔ b t ∧
        v.val (p t ⊔ b t) = t * (h + w) := by
      intro t ht
      obtain ⟨hsub, hb⟩ := ih.1 t ht
      have he : p t ⊓ b t = p t ⊓ c t :=
        le_antisymm (inf_le_inf_left _ (bound t ht)) (le_inf inf_le_left (pure t ht))
      have hi := size t ht
      rw [inc_eq] at hi
      refine ⟨sup_le_sup (sat t ht) hsub, ?_⟩
      have hv := v.modular (p t) (b t)
      rw [he] at hv
      linarith
    refine ⟨exactStep, tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (ih.2.add pair) tendsto_const_nhds ?_ ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ ht.le
      have hanti := inc_anti v (r t) ((ih.1 t ht).1.trans (bound t ht))
      unfold inc at *
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      apply (div_le_iff₀ ht).2
      rw [mul_comm]
      exact (v.mono (exactStep t ht).1).trans_eq (exactStep t ht).2

/-- Directed comparison after subtracting the exact second index. -/
theorem finite_comparison {v : Index M} {a b z : ℝ → M} {h m : ℝ}
    (l : Levels v a b h) (hz : ∀ t > 0, z t ≤ a t)
    (iz : ∀ t > 0, v.val (z t) = t * m) :
    (∀ t > 0, (v.val (a t) - v.val (z t)) / t ∈ Set.Icc 0 (h - m)) ∧
    Tendsto (fun t => (v.val (a t) - v.val (z t)) / t) atTop (𝓝 (h - m)) := by
  obtain ⟨he, hl⟩ := levels_limit l
  constructor
  · intro t ht
    obtain ⟨hs, hi⟩ := he t ht
    refine ⟨div_nonneg (sub_nonneg.mpr (v.mono (hz t ht))) ht.le, ?_⟩
    rw [div_le_iff₀ ht, iz t ht]
    linarith [v.mono hs]
  · apply (hl.sub (tendsto_const_nhds (x := m))).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [sub_div, iz t ht, mul_comm t m, mul_div_cancel_right₀ _ ht.ne']

#print axioms levels_limit
#print axioms finite_comparison

/-- H is divided by scale. Continuity is pointwise only. -/
structure Family (F : Type*) where
  finite : F → Prop
  trunc : F → ℕ → F
  fin : ∀ x n, finite (trunc x n)
  h : F → F → ℝ
  H : ℝ → F → F → ℝ
  tri : ∀ t > 0, ∀ x y z, H t x z ≤ H t x y + H t y z
  left : ∀ x, Tendsto (fun n => h (trunc x n) x) atTop (𝓝 0)
  right : ∀ x, Tendsto (fun n => h x (trunc x n)) atTop (𝓝 0)
  cont : ∀ x y, Tendsto (fun n => h (trunc x n) (trunc y n)) atTop (𝓝 (h x y))
  localCont : ∀ t > 0, ∀ x y,
    Tendsto (fun n => H t (trunc x n) (trunc y n)) atTop (𝓝 (H t x y))

variable {F : Type*} (p : Family F)

def Presented (v : Index M) : Prop :=
  ∀ x y, p.finite x → p.finite y →
    ∃ (a b z : ℝ → M) (h m : ℝ), Levels v a b h ∧
      (∀ t > 0, z t ≤ a t) ∧ (∀ t > 0, v.val (z t) = t * m) ∧
      p.h x y = h - m ∧
      (∀ t > 0, p.H t x y = (v.val (a t) - v.val (z t)) / t)

variable {v : Index M}
theorem finite_estimate (data : Presented p v) {x y : F}
    (hx : p.finite x) (hy : p.finite y) :
    (∀ t > 0, p.H t x y ∈ Set.Icc 0 (p.h x y)) ∧
    Tendsto (fun t => p.H t x y) atTop (𝓝 (p.h x y)) := by
  obtain ⟨a,b,z,h,m,l,hz,iz,hglob,hloc⟩ := data x y hx hy
  obtain ⟨hb,hl⟩ := finite_comparison l hz iz
  rw [hglob]
  constructor
  · intro t ht
    rw [hloc t ht]
    exact hb t ht
  · apply hl.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hloc t ht).symm

theorem contract (data : Presented p v) {t : ℝ} (ht : 0 < t) (x y : F) :
    p.H t x y ∈ Set.Icc 0 (p.h x y) := by
  have h := fun n => (finite_estimate p data (p.fin x n) (p.fin y n)).1 t ht
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (p.localCont t ht x y)
      (fun n => (h n).1),
    le_of_tendsto_of_tendsto' (p.localCont t ht x y) (p.cont x y) (fun n => (h n).2)⟩


theorem comparison_limit (data : Presented p v) (x y : F) :
    Tendsto (fun t => p.H t x y) atTop (𝓝 (p.h x y)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    have hh : Tendsto (fun n => p.h (p.trunc x n) (p.trunc y n) -
        p.h (p.trunc x n) x - p.h y (p.trunc y n)) atTop (𝓝 (p.h x y)) := by
      simpa only [sub_zero] using ((p.cont x y).sub (p.left x)).sub (p.right y)
    obtain ⟨n, hn⟩ := ((tendsto_order.1 hh).1 b hb).exists
    have hf := (finite_estimate p data (p.fin x n) (p.fin y n)).2
    have hl := (hf.sub (tendsto_const_nhds (x := p.h (p.trunc x n) x))).sub
        (tendsto_const_nhds (x := p.h y (p.trunc y n)))
    filter_upwards [eventually_gt_atTop (0 : ℝ), (tendsto_order.1 hl).1 b hn] with t ht h
    linarith [(contract p data ht (p.trunc x n) x).2, (contract p data ht y (p.trunc y n)).2,
      p.tri t ht (p.trunc x n) x (p.trunc y n), p.tri t ht x y (p.trunc y n)]
  · intro b hb
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact lt_of_le_of_lt (contract p data ht x y).2 hb

/-- Use both orders of the shift in the measure space. D is the scaled distance. -/
theorem distance_limit (data : Presented p v)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (x y : Ω → F)
    (meas : ∀ t > 0, AEStronglyMeasurable (fun s => p.H t (x s) (y s)) μ)
    (hint : Integrable (fun s => p.h (x s) (y s)) μ)
    (D : ℝ → ℝ) (d : ℝ) (pos : ∀ t > 0, 0 ≤ D t) (nn : 0 ≤ d)
    (localLaw : ∀ t > 0, (D t)^2 = 2 * ∫ s, p.H t (x s) (y s) ∂μ)
    (globalLaw : d^2 = 2 * ∫ s, p.h (x s) (y s) ∂μ) :
    Tendsto D atTop (𝓝 d) := by
  have lim : Tendsto (fun t => ∫ s, p.H t (x s) (y s) ∂μ) atTop
      (𝓝 (∫ s, p.h (x s) (y s) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => p.h (x s) (y s))
      ?_ ?_ hint (Eventually.of_forall (fun s => comparison_limit p data (x s) (y s)))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact meas t ht
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact Eventually.of_forall fun s => by
        obtain ⟨a,b⟩ := contract p data ht (x s) (y s)
        rwa [Real.norm_eq_abs, abs_of_nonneg a]
  have h := (lim.const_mul 2).sqrt
  rw [← globalLaw, Real.sqrt_sq nn] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (congrArg Real.sqrt (localLaw t ht).symm).trans (Real.sqrt_sq (pos t ht))

#print axioms contract
#print axioms comparison_limit
#print axioms distance_limit
end Gaussian.Rays
