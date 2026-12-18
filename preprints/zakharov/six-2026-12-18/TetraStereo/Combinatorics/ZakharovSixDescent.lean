import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Cast.Order

/-!
# Rational specialization with one remaining height direction per support

The same rational linear projection of the coefficient field is applied to every
height entry. The exceptional values to avoid can be chosen one per support.
This argument uses no bounds on the number of projected sites or their overlap.
-/

noncomputable section

namespace Zakharov.Six

variable {K ι H P : Type*} [Field K] [CharZero K]

/-- One rational linear functional fixes rational entries and avoids every
nonzero member of a finite list. -/
theorem avoidFinite {S : Type*} [Finite S] (u : S → K) (hu : ∀ s, u s ≠ 0) :
    ∃ f : K →ₗ[ℚ] ℚ, f 1 = 1 ∧ ∀ s, f (u s) ≠ 0 := by
  letI : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
  let v : Option S → K := fun i => i.elim 1 u
  have hv : ∀ i, v i ≠ 0 := by
    rintro (_ | s)
    · exact one_ne_zero
    · exact hu s
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) v hv
  have h : g 1 ≠ 0 := hg none
  refine ⟨(g 1)⁻¹ • g, ?_, fun s => ?_⟩
  · exact inv_mul_cancel₀ h
  · exact mul_ne_zero (inv_ne_zero h) (hg (some s))

theorem project_rat (f : K →ₗ[ℚ] ℚ) (hf : f 1 = 1) (a : ℚ) :
    f (a : K) = a := by
  have h := f.map_smul a (1 : K)
  simpa [Algebra.smul_def, hf] using h

variable [Fintype ι]

/-- Height contribution of a rational relation between labels. -/
def weight {E : Type*} [AddCommGroup E] [Module ℚ E]
    (Y : ι → H → E) (d : ι → ℚ) (j : H) : E := ∑ i, d i • Y i j

/-- The space of rational affine relations on a projected support. -/
def OnBase (X : ι → P → ℚ) (s : Finset ι) (d : ι → ℚ) : Prop :=
  (∀ i, i ∉ s → d i = 0) ∧ ∑ i, d i = 0 ∧ weight X d = 0

/-- A local height test, allowed to use coefficients outside the rationals. -/
def Detects (R : (ι → ℚ) → Prop) (Y : ι → H → K) (d : ι → ℚ) : Prop :=
  ∃ g : Module.Dual K (H → K),
    (∀ e, R e → ∃ q : ℚ, g (weight Y e) = (q : K)) ∧ g (weight Y d) ≠ 0

/-- A rational combination of height coordinates whose values are rational on
all projected relations. These combinations survive scalar specialization. -/
def Visible [Fintype H] (R : (ι → ℚ) → Prop) (Y : ι → H → K) (d : ι → ℚ) : Prop :=
  ∃ a : H → ℚ, (∀ e, R e → ∃ q : ℚ, ∑ j, a j • weight Y e j = (q : K)) ∧
    (∑ j, a j • weight Y d j) ≠ 0

/-- The images of all relations missed by the rational combinations lie in
a single line. The line may vary arbitrarily with the support. -/
def LastLine [Fintype H] (R : (ι → ℚ) → Prop) (Y : ι → H → K) : Prop :=
  ∀ d e, R d → R e → ¬ Visible R Y d → ¬ Visible R Y e → weight Y d ≠ 0 →
    ∃ t : K, weight Y e = t • weight Y d

def project (f : K →ₗ[ℚ] ℚ) (Y : ι → H → K) (i : ι) (j : H) : ℚ := f (Y i j)

theorem project_weight (f : K →ₗ[ℚ] ℚ) (Y : ι → H → K) (d : ι → ℚ) (j : H) :
    f (weight Y d j) = weight (project f Y) d j := by
  simp [weight, project, map_sum, map_smul]

variable [Fintype H]

theorem visible_survives {R : (ι → ℚ) → Prop} {Y : ι → H → K} {d : ι → ℚ}
    (hd : R d) (h : Visible R Y d) (f : K →ₗ[ℚ] ℚ) (hf : f 1 = 1) :
    weight (project f Y) d ≠ 0 := by
  obtain ⟨a, hq, hn⟩ := h
  obtain ⟨q, hq⟩ := hq d hd
  intro hz
  have hval := congrArg f hq
  simp only [map_sum, map_smul, project_weight, hz, Pi.zero_apply, smul_zero,
    Finset.sum_const_zero, project_rat f hf] at hval
  exact hn (hq.trans (by rw [← hval, Rat.cast_zero]))

/-- Two vectors on the missed line are rationally proportional as soon as
one is detected by a local rational-valued linear test. -/
theorem rational_factor {R : (ι → ℚ) → Prop} {Y : ι → H → K} {d e : ι → ℚ}
    (h : LastLine R Y) (hd : R d) (he : R e) (nd : ¬ Visible R Y d)
    (ne : ¬ Visible R Y e) (dd : Detects R Y d) :
    ∃ t : ℚ, weight Y e = t • weight Y d := by
  obtain ⟨g, hq, hg⟩ := dd
  have hn : weight Y d ≠ 0 := fun hh => hg (by rw [hh, map_zero])
  obtain ⟨t, ht⟩ := h d e hd he nd ne hn
  obtain ⟨a, ha⟩ := hq d hd
  obtain ⟨b, hb⟩ := hq e he
  have ha' : (a : K) ≠ 0 := ha ▸ hg
  rw [ht, map_smul, ha, smul_eq_mul] at hb
  have ht' : ((b / a : ℚ) : K) = t := by
    rw [Rat.cast_div, div_eq_iff ha']
    exact hb.symm
  refine ⟨b / a, ?_⟩
  ext j
  rw [ht, Pi.smul_apply, Pi.smul_apply, Rat.smul_def, ht']
  rfl

/-- Selecting just one witness covers every rational relation on this support,
including those not used to choose the witness. -/
theorem one_witness {R : (ι → ℚ) → Prop} {Y : ι → H → K} (h : LastLine R Y) :
    ∃ u : K, u ≠ 0 ∧ ∀ f : K →ₗ[ℚ] ℚ, f 1 = 1 → f u ≠ 0 →
      ∀ e, R e → Detects R Y e → weight (project f Y) e ≠ 0 := by
  classical
  by_cases hh : ∃ d, R d ∧ Detects R Y d ∧ ¬ Visible R Y d
  · obtain ⟨d, hd, dd, nd⟩ := hh
    have hn : weight Y d ≠ 0 := by
      obtain ⟨g, _, hg⟩ := dd
      exact fun hz => hg (hz ▸ map_zero g)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    refine ⟨weight Y d j, hj, ?_⟩
    intro f hf hu e he de
    by_cases ve : Visible R Y e
    · exact visible_survives he ve f hf
    obtain ⟨t, ht⟩ := rational_factor h hd he nd ve dd
    have nt : t ≠ 0 := by
      intro hzero
      obtain ⟨l, _, hl⟩ := de
      exact hl (by rw [ht, hzero, zero_smul, map_zero])
    intro hz
    have heq := congrFun hz j
    rw [← project_weight, ht, Pi.smul_apply, map_smul, smul_eq_mul] at heq
    exact mul_ne_zero nt hu heq
  · refine ⟨1, one_ne_zero, ?_⟩
    intro f hf _ e he de
    exact visible_survives he (by_contra fun hne => hh ⟨e, he, de, hne⟩) f hf

/-- One common field projection works for the whole finite family, with no
restriction on the intersections. -/
theorem simultaneous {S : Type*} [Finite S] (R : S → (ι → ℚ) → Prop) (Y : ι → H → K)
    (h : ∀ s, LastLine (R s) Y) :
    ∃ f : K →ₗ[ℚ] ℚ, f 1 = 1 ∧
      ∀ s e, R s e → Detects (R s) Y e → weight (project f Y) e ≠ 0 := by
  choose u hu hw using fun s => one_witness (h s)
  obtain ⟨f, hf, hne⟩ := avoidFinite u hu
  exact ⟨f, hf, fun s => hw s f hf (hne s)⟩

end Zakharov.Six
