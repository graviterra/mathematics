import TetraStereo.Combinatorics.ZakharovSixPromote
import TetraStereo.Combinatorics.ZakharovSixLower

/-!
# Maintaining actual affine dimension when a coordinate is promoted

A nonzero covector can be rational on projected relations by vanishing
identically there. In that case one can drop a redundant height and add
any new rational coordinate. A surviving comparison supplies such a
coordinate independent of the old ones.
-/

noncomputable section
namespace Zakharov.Six
variable {n h d : ℕ} {K : Type} [Field K] [CharZero K]
variable {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (d+1) → K}

/-- The projected differences span the indicated rational space. -/
def Spans (X : Fin n → Fin h → ℚ) : Prop :=
  ∀ x, ∃ e : Fin n → ℚ, ∑ i, e i = 0 ∧ weight X e = x

def Full (X : Fin n → Fin h → ℚ) {k : ℕ} (Y : Fin n → Fin k → K) : Prop :=
  ∀ g : Module.Dual K (Fin k → K),
    (∀ e, OnBase X Finset.univ e → ∃ q : ℚ, g (weight Y e) = (q : K)) → g = 0

theorem Full.inactive (adm : Admissible X Y) (full : Full X Y) :
    ¬ Active X Finset.univ := by
  rintro ⟨w, hw, he⟩
  obtain ⟨g, hg, hn⟩ := adm.localTest w he
  rw [hw] at hg
  exact hn (by rw [full g hg, LinearMap.zero_apply])

theorem Spans.augmented {r : Fin n → ℚ} {d : Fin n → ℚ}
    (h : Spans X) (hd : OnBase X Finset.univ d)
    (hr : ∑ i, d i * r i ≠ 0) : Spans (Zakharov.Six.augmented X r) := by
  intro x
  obtain ⟨e, he, hx⟩ := h (fun j => x j.succ)
  let t := (x 0 - ∑ i, e i * r i) / ∑ i, d i * r i
  refine ⟨fun i => e i + t * d i, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd.2.1, he, mul_zero, zero_add]
  ext j
  cases j using Fin.cases with
  | zero =>
    simp only [weight, Zakharov.Six.augmented, Fin.cons_zero, smul_eq_mul,
      add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show t * (∑ i, d i * r i) = _ from div_mul_cancel₀ _ hr]
    ring
  | succ k =>
    have hv : ∑ i, d i * X i k = 0 := congrFun hd.2.2 k
    have hx' : ∑ i, e i * X i k = x k.succ := congrFun hx k
    simp only [weight, Zakharov.Six.augmented, Fin.cons_succ, smul_eq_mul,
      add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, hv, hx', mul_zero, add_zero]

theorem projected_comparison (hn : L 6 < n) (hd : h ≤ 6) (X : Fin n → Fin h → ℚ) :
    ∃ w : Comparison (Fin n), weight X (delta w) = 0 := by
  by_contra! he
  let Z (i : Fin n) (j : Fin 6) := if h' : j.val < h then X i ⟨j.val,h'⟩ else 0
  apply hn.not_ge
  apply intrinsic_bound Z
  intro w hw
  apply he w
  ext j
  simpa [weight, Z, j.isLt] using congrFun hw (Fin.castLE hd j)


/-- A lift stays admissible when the set of projected relations shrinks. -/
theorem restrict_base {P Q H : Type} {U : Fin n → P → ℚ} {V : Fin n → Q → ℚ}
    {Z : Fin n → H → K} (adm : Admissible U Z)
    (he : ∀ s d, OnBase V s d → OnBase U s d) : Admissible V Z := by
  apply Local.admissible
  intro w hw
  obtain ⟨g, hg, hn⟩ := adm.localTest w (he _ _ (delta_base w V hw)).2.2
  exact ⟨g, fun e h => hg e (he _ _ h), hn⟩

theorem augmented_base {s : Finset (Fin n)} {e r : Fin n → ℚ}
    (h : OnBase (augmented X r) s e) : OnBase X s e :=
  ⟨h.1, h.2.1, (augmented_weight h.2.2).1⟩

theorem promote_spanning (hn : L 6 < n) (hd : h ≤ 6)
    (adm : Admissible X Y) (sp : Spans X) (nf : ¬ Full X Y) :
    ∃ (X' : Fin n → Fin (h+1) → ℚ) (Y' : Fin n → Fin d → K),
      Spans X' ∧ Admissible X' Y' := by
  unfold Full at nf
  push_neg at nf
  obtain ⟨g, hr, hg⟩ := nf
  obtain ⟨r, Z, hz⟩ := promote_reading adm hg hr
  by_cases hh : ∃ e, OnBase X Finset.univ e ∧ ∑ i, e i * r i ≠ 0
  · obtain ⟨_, he, hne⟩ := hh
    exact ⟨_, Z, sp.augmented he hne, hz⟩
  push_neg at hh
  have ha : Admissible X Z := by
    apply restrict_base hz
    intro s e he
    refine ⟨he.1, he.2.1, ?_⟩
    ext j
    cases j using Fin.cases with
    | zero => simpa [weight, augmented] using hh e (he.mono (Finset.subset_univ _))
    | succ j => simpa [weight, augmented] using congrFun he.2.2 j
  obtain ⟨w, hw⟩ := projected_comparison hn hd X
  obtain ⟨r', _, _, _, _, hr'⟩ := ha w
  exact ⟨augmented X r', Z, sp.augmented ((delta_base w X hw).mono (Finset.subset_univ _)) hr',
    restrict_base ha (fun _ _ he => augmented_base he)⟩

theorem Active.promote_spanning (ha : Active X Finset.univ) (sp : Spans X)
    (adm : Admissible X Y) :
    ∃ (X' : Fin n → Fin (h+1) → ℚ) (Y' : Fin n → Fin d → K),
      Spans X' ∧ Admissible X' Y' := by
  obtain ⟨w, he, hw⟩ := ha
  obtain ⟨r, c, a, g, hrow, ne⟩ := adm w
  have hd := delta_base w X hw
  have ng : g ≠ 0 := by
    have hh := eval_affine hrow hd
    intro hz
    rw [hz, LinearMap.zero_apply] at hh
    exact ne (by exact_mod_cast hh.symm)
  rw [he] at hrow hd
  obtain ⟨Z, hz⟩ := promote_affine adm (c := c) (a := a) ng (fun i => hrow i (Finset.mem_univ i))
  exact ⟨_, Z, sp.augmented hd ne, hz⟩

end Zakharov.Six
