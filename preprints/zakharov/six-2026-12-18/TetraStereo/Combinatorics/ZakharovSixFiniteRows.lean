import TetraStereo.Combinatorics.ZakharovSixDirections

/-!
# Finitely many separating rows for each comparison support

All rational-valued affine readings on a fixed support form a rational
vector space. Projecting the standard basis to this space gives a common
bound of n generators per support, without enumerating comparisons.
-/

noncomputable section
namespace Zakharov.Six

variable {K : Type} [Field K] [CharZero K] {n d : ℕ}

private def supportRows (Y : Fin n → Fin d → K) (s : Finset (Fin n)) :
    Submodule ℚ (Fin n → ℚ) where
  carrier := {r | ∃ (c : K) (g : Module.Dual K (Fin d → K)),
    ∀ i ∈ s, (r i : K) = c + g (Y i)}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro r t ⟨c, g, hg⟩ ⟨b, f, hf⟩
    refine ⟨c+b, g+f, fun i hi => ?_⟩
    simp only [Pi.add_apply, Rat.cast_add, hg i hi, hf i hi, LinearMap.add_apply]
    ring
  smul_mem' := by
    rintro q r ⟨c, g, hg⟩
    refine ⟨(q : K)*c, (q : K) • g, fun i hi => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, hg i hi,
      LinearMap.smul_apply, mul_add]

private def testRow (w : Comparison (Fin n)) : Module.Dual ℚ (Fin n → ℚ) where
  toFun r := ∑ i, delta w i * r i
  map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm]

private theorem rows_on (Y : Fin n → Fin d → K) (s : Finset (Fin n)) :
    ∃ A : Configuration (Fin n) n,
      (∀ w : Comparison (Fin n), (∀ k, w.agrees (fun i => A i k)) →
        ∀ r ∈ supportRows Y s, testRow w r = 0) ∧
      ∀ k, ∃ (c : K) (g : Module.Dual K (Fin d → K)), ∀ i ∈ s,
        (A i k : K) = c + g (Y i) := by
  let S := supportRows Y s
  obtain ⟨P, hP⟩ := (LinearMap.id : S →ₗ[ℚ] S).exists_extend
  let B (k : Fin n) := P (Pi.single k 1)
  obtain ⟨D, A, hd, ha⟩ := clear (fun i k => (B k).val i)
  refine ⟨A, ?_, ?_⟩
  · intro w hw r hr
    have hk (k : Fin n) : testRow w (B k).val = 0 := by
      have he : testRow w (fun i => (A i k : ℚ)) = 0 := by
        change (∑ i, delta w i * (A i k : ℚ)) = 0
        rw [delta_sum, sub_eq_zero]
        have e := hw k
        unfold Comparison.agrees at e
        exact_mod_cast e
      have hz : (fun i => (A i k : ℚ)) = D • (B k).val := funext fun i => ha i k
      rw [hz, map_smul, smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_left hd.ne'
    let F := (testRow w).comp (S.subtype.comp P)
    have hF : F r = 0 := by
      have hB (k) : F (Pi.single k 1) = 0 := hk k
      rw [pi_eq_sum_univ' r, map_sum]
      simp [map_smul, hB]
    have e : P r = (⟨r, hr⟩ : S) := LinearMap.congr_fun hP ⟨r, hr⟩
    simpa only [F, LinearMap.comp_apply, e, Submodule.subtype_apply] using hF
  · intro k
    obtain ⟨c, g, hg⟩ := (B k).property
    refine ⟨(D : K)*c, (D : K) • g, fun i hi => ?_⟩
    have he := congrArg (fun q : ℚ => (q : K)) (ha i k)
    simpa only [Rat.cast_intCast, Rat.cast_mul, hg i hi, mul_add, LinearMap.smul_apply,
      smul_eq_mul] using he

/-- On each support one integral matrix suffices for all comparisons with
that support. Each column remains affine there over the original field. -/
theorem finite_rows {Y : Fin n → Fin d → K}
    (ha : Admissible (fun _ : Fin n => (0 : Fin 0 → ℚ)) Y) :
    ∃ (m : ℕ) (A : Finset (Fin n) → Configuration (Fin n) m),
      (∀ w : Comparison (Fin n), ¬ ∀ k, w.agrees (fun i => A (used w) i k)) ∧
      ∀ s k, ∃ (c : K) (g : Module.Dual K (Fin d → K)),
        ∀ i ∈ s, (A s i k : K) = c + g (Y i) := by
  choose A hA hg using rows_on Y
  refine ⟨n, A, fun w hw => ?_, hg⟩
  obtain ⟨r, c, a, g, hr, hn⟩ := ha w
  exact hn (hA (used w) w hw r ⟨c, g, by simpa only [map_zero, add_zero] using hr⟩)

end Zakharov.Six
