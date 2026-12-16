import TetraStereo.KernelOnly
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Sharp perturbation of a clipped memory threshold -/
namespace TetraStereo.Combinatorics.Universal.Erasure
open Filter Set Real
open scoped Topology
noncomputable section

/-- The balance inequalities also cover thresholds clipped to either endpoint. -/
def Balance (F : ℝ → ℝ) (r : ℝ) :=
  r ∈ Icc (0:ℝ) 1 ∧ (0 < r → F r ≤ 0) ∧ (r < 1 → 0 ≤ F r)

def Crossing (F : ℝ → ℝ) (r : ℝ) :=
  IsLeast {u : ℝ | u ∈ Icc (0:ℝ) 1 ∧ 0 ≤ F u} r ∨
  (r = 1 ∧ ∀ u ∈ Icc (0:ℝ) 1, F u < 0)

variable {F : ℝ → ℝ} {r a e : ℝ}

theorem Crossing.balance (h : Crossing F r) (c : Continuous F) : Balance F r := by
  rcases h with h|⟨rfl,h⟩
  · refine ⟨h.1.1,fun p => ?_,fun _ => h.1.2⟩
    by_contra! b
    obtain ⟨x,q,t,u⟩ := ((c.continuousAt.eventually (lt_mem_nhds b)).filter_mono
      (nhdsWithin_le_nhds (a := r) (s := Iio r)) |>.and (Ioo_mem_nhdsLT p)).exists
    exact u.not_ge (h.2 ⟨⟨t.le,u.le.trans h.1.1.2⟩,q.le⟩)
  exact ⟨⟨zero_le_one,le_rfl⟩,fun _ => (h _ ⟨zero_le_one,le_rfl⟩).le,fun b => (lt_irrefl _ b).elim⟩

def clip (x : ℝ) := max 0 (min 1 x)

/-- Only the error at the measured threshold is needed. -/
theorem Balance.sharp (h : Balance F r) (he : 0 ≤ e)
    (b : |F r - 8 * (r-a)| ≤ e) : |r - clip a| ≤ e / 8 := by
  have l := h.1.1
  have u := h.1.2
  obtain ⟨b1,b2⟩ := abs_le.mp b
  unfold clip
  rw [abs_le]
  constructor
  · rcases lt_or_eq_of_le u with t|t
    · have q := h.2.2 t
      have z := min_le_right (1:ℝ) a
      rcases max_choice (0:ℝ) (min 1 a) with m|m <;> rw [m] <;> linarith
    have k := max_le zero_le_one (min_le_left (1:ℝ) a)
    linarith
  rcases lt_or_eq_of_le l with t|t
  · have q := h.2.1 t
    have k := le_max_right (0:ℝ) (min 1 a)
    rcases min_choice (1:ℝ) a with m|m <;> rw [m] at k ⊢ <;> linarith
  have k := le_max_left (0:ℝ) (min 1 a)
  linarith

def Uniform (f : ℝ → ℝ → ℝ) (v : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ r ∈ Icc (0:ℝ) 1, |f L r - v| ≤ ε

variable {G D : ℝ → ℝ → ℝ} {R A : ℝ → ℝ} {c : ℝ}

def Law (G : ℝ → ℝ → ℝ) (A : ℝ → ℝ) :=
  Uniform (fun L r => G L r - 8 * (r - A L)) 0

/-- The analytical expansion of the undeleted score is a separate hypothesis.
A deletion of normalized size 2c shifts the center by c/4 before clipping. -/
theorem shifted (base : Law G A) (lost : Uniform D (2*c))
    (bal : ∀ᶠ L in atTop, Balance (fun r => G L r - D L r) (R L)) :
    Tendsto (fun L => R L - clip (A L + c/4)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [base ε hε,lost ε hε,bal] with L b d h
  have b' := abs_le.mp (b _ h.1)
  have d' := abs_le.mp (d _ h.1)
  have l : |G L (R L) - D L (R L) - 8 * (R L - (A L + c/4))| ≤ 2*ε := by
    rw [abs_le]
    constructor <;> linarith only [b'.1,b'.2,d'.1,d'.2]
  rw [Real.dist_eq,sub_zero]
  exact (h.sharp (by positivity) l).trans_lt (by linarith)

/-- With an interior reference, an unchanged profile forces the actual
loss at the measured balance point to vanish. -/
theorem necessary (base : Law G A)
    (bal : ∀ᶠ L in atTop, Balance (fun r => G L r - D L r) (R L))
    {δ : ℝ} (hd : 0 < δ) (sep : ∀ᶠ L in atTop, A L ∈ Icc δ (1-δ))
    (same : Tendsto (fun L => R L - A L) atTop (𝓝 0)) :
    Tendsto (fun L => D L (R L)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [base (ε/2) (by positivity),bal,sep,
    Metric.tendsto_nhds.mp same (min δ (ε/16)) (by positivity)] with L b h s t
  rw [Real.dist_eq,sub_zero,lt_min_iff] at t
  obtain ⟨t1,t2⟩ := abs_lt.mp t.1
  have r1 : 0 < R L := by linarith only [s.1,t1]
  have r2 : R L < 1 := by linarith only [s.2,t2]
  obtain ⟨u,v⟩ := abs_lt.mp t.2
  obtain ⟨l,w⟩ := abs_le.mp (b _ h.1)
  have e : G L (R L) - D L (R L) = 0 := le_antisymm (h.2.1 r1) (h.2.2 r2)
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith only [u,v,l,w,e]

end
assert_kernel_only Crossing.balance
assert_kernel_only Balance.sharp
assert_kernel_only shifted
assert_kernel_only necessary
end TetraStereo.Combinatorics.Universal.Erasure
