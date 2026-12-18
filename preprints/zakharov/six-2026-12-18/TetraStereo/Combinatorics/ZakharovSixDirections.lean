import TetraStereo.Combinatorics.ZakharovSixUnit
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Local affine readings and descent through two heights

A support may have a primary reading that is rational only up to a scale.
A separate scale is allowed on each support. All supports use the same
two height coordinates. No hypothesis of disjointness or localization is used.
-/

noncomputable section
namespace Zakharov.Six

variable {K : Type*} [Field K] [CharZero K] {ι P H : Type} [Fintype ι]

/-- For each comparison some rational-valued affine reading on its labels
distinguishes the two barycentric representations. -/
def Admissible (X : ι → P → ℚ) (Y : ι → H → K) : Prop :=
  ∀ w : Comparison ι, ∃ (r : ι → ℚ) (c : K) (a : (P → ℚ) →ₗ[ℚ] K)
    (g : Module.Dual K (H → K)),
    (∀ i ∈ used w, (r i : K) = c + a (X i) + g (Y i)) ∧
    ∑ i, delta w i * r i ≠ 0

theorem weight_eq_sum {E : Type*} [AddCommGroup E] [Module ℚ E]
    (Y : ι → H → E) (d : ι → ℚ) : weight Y d = ∑ i, d i • Y i := by
  ext j
  simp [weight, Finset.sum_apply]

theorem eval_affine {X : ι → P → ℚ} {Y : ι → H → K} {s : Finset ι}
    {r : ι → ℚ} {c : K} {a : (P → ℚ) →ₗ[ℚ] K} {g : Module.Dual K (H → K)}
    (h : ∀ i ∈ s, (r i : K) = c + a (X i) + g (Y i))
    {d : ι → ℚ} (hd : OnBase X s d) :
    g (weight Y d) = ((∑ i, d i * r i : ℚ) : K) := by
  have he : (∑ i, d i • (r i : K)) = ∑ i, d i • (c + a (X i) + g (Y i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s
    · rw [h i hi]
    · rw [hd.1 i hi, zero_smul, zero_smul]
  have hz : ∑ i, d i • a (X i) = 0 := by
    simpa only [weight_eq_sum, map_sum, map_smul, map_zero] using congrArg a hd.2.2
  have hv : g (weight Y d) = ∑ i, d i • g (Y i) := by
    change (g.restrictScalars ℚ) (weight Y d) = _
    rw [weight_eq_sum, map_sum]
    simp [map_smul]
  rw [hv]
  simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hd.2.1,
    zero_smul, hz, zero_add] at he
  rw [← he]
  simp [Rat.smul_def]

theorem Admissible.localTest {X : ι → P → ℚ} {Y : ι → H → K}
    (h : Admissible X Y) : Local X Y := by
  intro w hw
  obtain ⟨r, _, _, g, hg, hr⟩ := h w
  refine ⟨g, fun d hd => ⟨_, eval_affine hg hd⟩, ?_⟩
  rw [eval_affine hg (delta_base w X hw)]
  exact_mod_cast hr

theorem LastLine.mono [Fintype H] {R S : (ι → ℚ) → Prop} {Y : ι → H → K}
    (h : LastLine R Y) (le : ∀ d, S d → R d) : LastLine S Y := by
  have vis (d) : Visible R Y d → Visible S Y d := by
    rintro ⟨a, ha, ne⟩
    exact ⟨a, fun e he => ha e (le e he), ne⟩
  exact fun d e hd he nd ne => h d e (le d hd) (le e he) (mt (vis d) nd) (mt (vis e) ne)

theorem OnBase.mono {X : ι → P → ℚ} {s t : Finset ι} {d : ι → ℚ}
    (hs : OnBase X s d) (h : s ⊆ t) : OnBase X t d :=
  ⟨fun i hi => hs.1 i (mt (@h i) hi), hs.2⟩

theorem lastLine_one (R : (ι → ℚ) → Prop) (Y : ι → Fin 1 → K) : LastLine R Y := by
  intro d e _ _ _ _ hn
  have h : weight Y d 0 ≠ 0 := fun hz => hn (funext fun j => by
    rw [Subsingleton.elim j 0, hz, Pi.zero_apply])
  refine ⟨weight Y e 0 / weight Y d 0, ?_⟩
  ext j
  rw [Subsingleton.elim j 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h]

/-- The one-free-coordinate case of the six-dimensional size bound. -/
theorem six_one {n : ℕ} {X : Fin n → Fin 5 → ℚ} {Y : Fin n → Fin 1 → K}
    (h : Admissible X Y) : n ≤ L 6 :=
  bound finSumFinEquiv h.localTest fun s _ => lastLine_one (OnBase X s) Y


/-- The primary direction has rational coordinates in the chosen frame,
though the values of its reading may have an arbitrary common scale. -/
def Primary (R : (ι → ℚ) → Prop) (Y : ι → Fin 2 → K) : Prop :=
  ∃ (a b : ℚ) (t : K), (a ≠ 0 ∨ b ≠ 0) ∧ t ≠ 0 ∧
    ∀ d, R d → ∃ q : ℚ, a • weight Y d 0 + b • weight Y d 1 = q • t

theorem Primary.mono {R S : (ι → ℚ) → Prop} {Y : ι → Fin 2 → K}
    (h : Primary R Y) (le : ∀ d, S d → R d) : Primary S Y := by
  obtain ⟨a, b, t, ab, ht, hr⟩ := h
  exact ⟨a, b, t, ab, ht, fun d hd => hr d (le d hd)⟩

omit [CharZero K] in
theorem line_two {a b : K} (hab : a ≠ 0 ∨ b ≠ 0) {v w : Fin 2 → K}
    (hv : a * v 0 + b * v 1 = 0) (hw : a * w 0 + b * w 1 = 0)
    (hn : v ≠ 0) : ∃ t : K, w = t • v := by
  have hd : w 0 * v 1 = w 1 * v 0 := by
    rcases hab with ha | hb
    · apply mul_left_cancel₀ ha
      linear_combination v 1 * hw - w 1 * hv
    · apply mul_left_cancel₀ hb
      linear_combination w 0 * hv - v 0 * hw
  by_cases h : v 0 = 0
  · have h' : v 1 ≠ 0 := fun e => hn (funext fun i => by fin_cases i <;> assumption)
    refine ⟨w 1 / v 1, funext fun i => ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
    · field_simp
      exact hd
    · exact (div_mul_cancel₀ _ h').symm
  · refine ⟨w 0 / v 0, funext fun i => ?_⟩
    fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
    · exact (div_mul_cancel₀ _ h).symm
    · field_simp
      exact hd.symm



/-- One scalar protects the primary reading. A second scalar suffices for
all detectable rational relations in the primary kernel. -/
theorem Primary.witnesses {R : (ι → ℚ) → Prop} {Y : ι → Fin 2 → K}
    (h : Primary R Y) :
    ∃ t u : K, t ≠ 0 ∧ u ≠ 0 ∧ ∀ f : K →ₗ[ℚ] ℚ, f 1 = 1 → f t ≠ 0 → f u ≠ 0 →
      ∀ d, R d → Detects R Y d → weight (project f Y) d ≠ 0 := by
  obtain ⟨a, b, t, hab, ht, hr⟩ := h
  let S d := R d ∧ a • weight Y d 0 + b • weight Y d 1 = 0
  have hs : LastLine S Y := by
    intro d e hd he _ _ hn
    apply line_two (a := (a : K)) (b := (b : K)) _ _ _ hn
    · exact_mod_cast hab
    · simpa [Rat.smul_def] using hd.2
    · simpa [Rat.smul_def] using he.2
  obtain ⟨u, hu, hw⟩ := one_witness hs
  refine ⟨t, u, ht, hu, ?_⟩
  intro f hf ft fu d hd dd hz
  obtain ⟨q, hq⟩ := hr d hd
  have hq' := congrArg f hq
  simp only [map_add, map_smul, project_weight, hz, Pi.zero_apply, mul_zero,
    add_zero, smul_eq_mul] at hq'
  have z := (mul_eq_zero.mp hq'.symm).resolve_right ft
  obtain ⟨g, hg, ng⟩ := dd
  exact hw f hf fu d ⟨hd, by rw [hq, z, zero_smul]⟩
    ⟨g, fun e he => hg e he.1, ng⟩ hz


end Zakharov.Six
