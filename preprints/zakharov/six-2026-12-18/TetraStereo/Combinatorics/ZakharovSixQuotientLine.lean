import TetraStereo.Combinatorics.ZakharovSixSpan

/-!
# One projection of the heights for many local changes of coordinates

After choosing a new rational base, inspect only the comparisons that
still survive. On each such support it suffices that the old height
images of the new base relations lie in some proper hyperplane. These
hyperplanes may all differ. A generic line misses each of them, so a
single quotient by that line loses no information needed on any support.
-/

noncomputable section
namespace Zakharov.Six

variable {K : Type} [Field K] [CharZero K] {n h k d : ℕ}

private def removeAlong (v : Fin (k+1) → K) (g : Module.Dual K (Fin (k+1) → K)) :
    (Fin (k+1) → K) →ₗ[K] (Fin (k+1) → K) :=
  LinearMap.id - g.smulRight ((g v)⁻¹ • v)

omit [CharZero K] in
private theorem removeAlong_apply (v y : Fin (k+1) → K)
    (g : Module.Dual K (Fin (k+1) → K)) :
    removeAlong v g y = y - (g y * (g v)⁻¹) • v := by
  simp [removeAlong, smul_smul]

/-- One quotient map has a left inverse on every hyperplane of a
finite family. The family is allowed to be empty. -/
theorem common_quotient {S : Type} [Finite S]
    (g : S → Module.Dual K (Fin (k+1) → K)) (hg : ∀ i, g i ≠ 0) :
    ∃ (P : (Fin (k+1) → K) →ₗ[K] (Fin k → K))
      (Q : S → (Fin k → K) →ₗ[K] (Fin (k+1) → K)),
      ∀ i y, g i y = 0 → Q i (P y) = y := by
  letI : Infinite K := Infinite.of_injective (fun n : ℕ => (n : K)) Nat.cast_injective
  let a : Module.Dual K (Fin (k+1) → K) := LinearMap.proj 0
  have ha : a ≠ 0 := by
    intro he
    exact one_ne_zero (α := K) (LinearMap.congr_fun he (fun _ => 1))
  let b (i : Option S) := i.elim a g
  have hb (i : Option S) : ∃ y, b i y ≠ 0 := by
    by_contra! hz
    have : b i = 0 := LinearMap.ext hz
    cases i with
    | none => exact ha this
    | some s => exact hg s this
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists b hb
  obtain ⟨P, Q, hQ⟩ := kernel_coordinates a ha
  refine ⟨P.comp (removeAlong v a), fun i => (removeAlong v (g i)).comp Q, ?_⟩
  intro i y hy
  have h₀ : a v ≠ 0 := hv none
  have hi : g i v ≠ 0 := hv (some i)
  have he : a (removeAlong v a y) = 0 := by
    rw [removeAlong_apply, map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ h₀,
      mul_one, sub_self]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hQ _ he,
    removeAlong_apply, removeAlong_apply, map_sub, hy, map_smul, smul_eq_mul,
    zero_sub, neg_mul, mul_assoc, mul_inv_cancel₀ hi, mul_one, neg_smul]
  abel

/-- No nonzero field covector kills all the height images of rational
affine relations of the base on this support. -/
def HeightSpan (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K)
    (s : Finset (Fin n)) : Prop :=
  ∀ g : Module.Dual K (Fin k → K), (∀ e, OnBase X s e → g (weight Y e) = 0) → g = 0

variable {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (k+1) → K}

/-- Drop a height even if the missing direction depends on the
support. There are no conditions on inactive sets. -/
theorem compress (adm : Admissible X Y)
    (small : ∀ s, Active X s → ¬ HeightSpan X Y s) :
    ∃ P : (Fin (k+1) → K) →ₗ[K] (Fin k → K), Admissible X (P ∘ Y) := by
  have ex (s : Supports X) : ∃ g : Module.Dual K (Fin (k+1) → K),
      (∀ e, OnBase X s.val e → g (weight Y e) = 0) ∧ g ≠ 0 := by
    have hn := small s.val s.property
    unfold HeightSpan at hn
    push_neg at hn
    exact hn
  choose g he hg using ex
  obtain ⟨P, Q, hQ⟩ := common_quotient g hg
  refine ⟨P, Local.admissible ?_⟩
  intro w hw
  let s : Supports X := ⟨used w, w, rfl, hw⟩
  have recover (e) (h : OnBase X (used w) e) : Q s (weight (P ∘ Y) e) = weight Y e := by
    rw [weight_linear, hQ s _ (he s e h)]
  obtain ⟨f, hf, hn⟩ := adm.localTest w hw
  refine ⟨f.comp (Q s), fun e h => ?_, ?_⟩
  · rw [LinearMap.comp_apply, recover e h]
    exact hf e h
  rw [LinearMap.comp_apply, recover _ (delta_base w X hw)]
  exact hn

/-- The new coordinate can be chosen freely. It need not be affine in
the old array, or match any original reading. -/
theorem exchange (adm : Admissible X Y) (r : Fin n → ℚ)
    (small : ∀ s, Active (augmented X r) s → ¬ HeightSpan (augmented X r) Y s) :
    ∃ Z : Fin n → Fin k → K, Admissible (augmented X r) Z := by
  obtain ⟨_, hz⟩ := compress (restrict_base adm (fun _ _ h => augmented_base h)) small
  exact ⟨_, hz⟩

/-- The rational label row can use a different nonzero covector and
different affine correction on every surviving support. -/
theorem exchange_local (adm : Admissible X Y) (r : Fin n → ℚ)
    (hr : ∀ s, Active (augmented X r) s →
      ∃ (c : K) (a : (Fin h → ℚ) →ₗ[ℚ] K) (g : Module.Dual K (Fin (k+1) → K)),
        g ≠ 0 ∧ ∀ i ∈ s, (r i : K) = c + a (X i) + g (Y i)) :
    ∃ Z : Fin n → Fin k → K, Admissible (augmented X r) Z := by
  apply exchange adm
  intro s hs span
  obtain ⟨_, _, g, hg, he⟩ := hr s hs
  apply hg
  apply span
  intro e hd
  rw [eval_affine he (augmented_base hd), (augmented_weight hd.2.2).2, Rat.cast_zero]

end Zakharov.Six
