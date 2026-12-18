import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# A characteristic-zero field for the finite-field transfer

The vanishing ideal of a family of fields at an ultrafilter is already
maximal. Its quotient therefore reflects as well as preserves equality on
large sets. If the prime characteristics grow, distinct natural numbers
remain distinct in the quotient.
-/

noncomputable section
namespace Zakharov.Six

open Filter

variable {ι : Type} (F : ι → Type) [∀ i, Field (F i)] (u : Ultrafilter ι)

/-- The sequences vanishing on a set belonging to the ultrafilter. -/
def zeroIdeal : Ideal (∀ i, F i) where
  carrier := {x | ∀ᶠ i in (u : Filter ι), x i = 0}
  zero_mem' := Eventually.of_forall fun _ => rfl
  add_mem' := fun {_ _} hx hy => (Eventually.and hx hy).mono fun i hi =>
    by rw [Pi.add_apply, hi.1, hi.2, zero_add]
  smul_mem' := fun c _ hx => Eventually.mono hx fun i hi =>
    by rw [smul_eq_mul, Pi.mul_apply, hi, mul_zero]

theorem zeroIdeal_maximal : (zeroIdeal F u).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨?_, ?_⟩
  · intro h
    change ∀ᶠ i in (u : Filter ι), (1 : F i) = 0 at h
    obtain ⟨_, h0⟩ := h.exists
    exact one_ne_zero h0
  · intro J x le hx hxJ
    have hne := (u.em fun i => x i = 0).resolve_left hx
    let y : ∀ i, F i := fun i => (x i)⁻¹
    have h : 1 - y * x ∈ zeroIdeal F u := by
      refine hne.mono fun i hi => ?_
      rw [Pi.sub_apply, Pi.one_apply, Pi.mul_apply, inv_mul_cancel₀ hi, sub_self]
    have h' := J.add_mem (le h) (J.mul_mem_left y hxJ)
    rwa [sub_add_cancel] at h'

/-- The exact kernel of the limit homomorphism. -/
theorem limit_field_exact (p : ℕ → ℕ) (hp : ∀ i, (p i).Prime) (hg : ∀ i, i ≤ p i)
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (φ : (∀ i, ZMod (p i)) →+* K),
      Function.Surjective φ ∧ ∀ x, φ x = 0 ↔ ∀ᶠ i in (u : Filter ℕ), x i = 0 := by
  letI fact (i : ℕ) : Fact (p i).Prime := ⟨hp i⟩
  let I := zeroIdeal (fun i => ZMod (p i)) u
  letI hI : I.IsMaximal := zeroIdeal_maximal _ _
  letI := Ideal.Quotient.field I
  let φ := Ideal.Quotient.mk I
  have ker (x) : φ x = 0 ↔ ∀ᶠ i in (u : Filter ℕ), x i = 0 :=
    Ideal.Quotient.eq_zero_iff_mem
  have ch : CharZero ((∀ i, ZMod (p i)) ⧸ I) := by
    constructor
    intro a b he
    have h : φ ((a : ∀ i, ZMod (p i)) - b) = 0 := by
      rw [map_sub, map_natCast, map_natCast, he, sub_self]
    obtain ⟨i, hi, heq⟩ := (((eventually_gt_atTop (max a b)).filter_mono hu).and
      ((ker _).mp h)).exists
    have ha := lt_of_le_of_lt (le_max_left a b) (hi.trans_le (hg i))
    have hb := lt_of_le_of_lt (le_max_right a b) (hi.trans_le (hg i))
    rw [Pi.sub_apply, Pi.natCast_apply, Pi.natCast_apply, sub_eq_zero,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at heq
    exact heq
  exact ⟨_, inferInstance, ch, φ, Ideal.Quotient.mk_surjective, ker⟩

theorem limit_field (p : ℕ → ℕ) (hp : ∀ i, (p i).Prime) (hg : ∀ i, i ≤ p i)
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (φ : (∀ i, ZMod (p i)) →+* K),
      ∀ x, (∀ᶠ i in (u : Filter ℕ), x i = 0) → φ x = 0 := by
  obtain ⟨K, hK, h0, φ, _, hφ⟩ := limit_field_exact p hp hg u hu
  exact ⟨K, hK, h0, φ, fun x => (hφ x).mpr⟩

end Zakharov.Six
