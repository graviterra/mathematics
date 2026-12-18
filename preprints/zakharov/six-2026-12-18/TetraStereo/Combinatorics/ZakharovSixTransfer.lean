import TetraStereo.Combinatorics.ZakharovSixDirections
import TetraStereo.Combinatorics.PhaseSpan

/-!
# From hollow prime configurations to algebraic admissibility

The character obstruction supplies a separating integer row for each
comparison. Comparisons on the same support may use different rows.
The affine coefficients of a chosen row over the prime fields can vary
with the index. Applying the same ring homomorphism to all coefficient and
coordinate sequences recovers the row over the target field.
-/

namespace Zakharov.Six
open Filter
open scoped Classical

variable {K : Type*} [Field K] {n d : ℕ}

/-- The integer rows selected by the phase test stay in the affine row space
on their original supports. Only containment of the eventually zero sequences
in the kernel is needed. -/
theorem transfer_row {p : ℕ → ℕ} (prime : ∀ j, (p j).Prime)
    {X : ∀ j, Fin n → Fin d → ZMod (p j)} {u : Ultrafilter ℕ}
    (Φ : (∀ j, ZMod (p j)) →+* K)
    (hΦ : ∀ f, (∀ᶠ j in (u : Filter ℕ), f j = 0) → Φ f = 0)
    {I : Support (Fin n)} {r : Zakharov.Row (Fin n)} (hr : Phase.rows u X I r) :
    ∃ (c : K) (g : Module.Dual K (Fin d → K)), ∀ i, I i →
      (r i : K) = c + g (fun k => Φ (fun j => X j i k)) := by
  have coeff (j : ℕ) : ∃ (c : ZMod (p j)) (v : Fin d → ZMod (p j)),
      Phase.NullRow (fun i : Subtype I => X j i.val) (fun i => r i.val) →
      ∀ i, I i → (r i : ZMod (p j)) = c + ∑ k, v k * X j i k := by
    letI : Fact (p j).Prime := ⟨prime j⟩
    by_cases hj : Phase.NullRow (fun i : Subtype I => X j i.val) (fun i => r i.val)
    · obtain ⟨c, v, hv⟩ := (Phase.nullRow_iff_affine _ _).mp hj
      exact ⟨c, v, fun _ i hi => hv ⟨i, hi⟩⟩
    · exact ⟨0, 0, fun h => (hj h).elim⟩
  choose c v hv using coeff
  let b (k : Fin d) : ∀ j, ZMod (p j) := fun j => v j k
  let g : Module.Dual K (Fin d → K) :=
    { toFun := fun z => ∑ k, Φ (b k) * z k
      map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
  refine ⟨Φ c, g, fun i hi => ?_⟩
  have hz : Φ ((r i : ∀ j, ZMod (p j)) -
      (c + ∑ k, b k * (fun j => X j i k))) = 0 := by
    apply hΦ
    unfold Phase.rows at hr
    refine hr.mono fun j hj => ?_
    simpa only [Pi.sub_apply, Pi.intCast_apply, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, b]
      using sub_eq_zero.mpr (hv j hj i hi)
  rw [map_sub, sub_eq_zero, map_intCast, map_add, map_sum] at hz
  simp only [map_mul] at hz
  exact hz

private theorem image_support {ι : Type} [Fintype ι] {w : Comparison ι} {i : ι}
    (hi : i ∈ used w) : w.imageSupport i := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
  exact ⟨j, hj⟩

/-- A common characteristic-zero realization of the prime-field coordinates
is admissible on every comparison, even though the separating rows and the
affine representations are chosen separately on different supports. -/
theorem transfer [CharZero K] (p : ℕ → ℕ) (prime : ∀ j, (p j).Prime)
    (X : ∀ j, Fin n → Fin d → ZMod (p j))
    (hollow : ∀ j, EmptySimplexPacking.Hollow (p j) (X j)) (u : Ultrafilter ℕ)
    (Φ : (∀ j, ZMod (p j)) →+* K)
    (hΦ : ∀ f, (∀ᶠ j in (u : Filter ℕ), f j = 0) → Φ f = 0) :
    Admissible (fun _ : Fin n => (0 : Fin 0 → ℚ))
      (fun i k => Φ (fun j => X j i k)) := by
  intro w
  have h : ¬ ∀ r, Phase.rows u X w.imageSupport r → w.Integral r :=
    Phase.obstruction u X (fun j => (prime j).ne_zero) hollow w
  obtain ⟨r, hrow⟩ := not_forall.mp h
  obtain ⟨hr, hn⟩ := Classical.not_imp.mp hrow
  obtain ⟨c, g, hg⟩ := transfer_row prime Φ hΦ hr
  refine ⟨fun i => (r i : ℚ), c, 0, g, ?_, ?_⟩
  · intro i hi
    simpa using hg i (image_support hi)
  · rw [delta_sum, ne_eq, sub_eq_zero]
    intro he
    apply hn
    apply Comparison.agrees.integral
    unfold Comparison.agrees
    exact_mod_cast he

end Zakharov.Six
