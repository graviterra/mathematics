import TetraStereo.Combinatorics.ZakharovSixQuotientLine

/-!
# A linear obstruction to replacing one coordinate

For a support s let D(s) be its rational affine relations on the base.
Inside D(s), erase all relations that no rational-valued height reading
can detect. Span those erased relations jointly across a cover. A single
rational coordinate can be inserted if each member of the cover retains
some relation in the quotient. The cover need only see active supports
whose height images span the height space.
-/

noncomputable section
namespace Zakharov.Six

variable {K : Type} [Field K] [CharZero K] {n h k : ℕ}

def silentSpan (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K)
    (C : Finset (Fin n) → Prop) : Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ {e | ∃ s, C s ∧ OnBase X s e ∧ ¬ Detects (OnBase X s) Y e}

private def tests (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K)
    (s : Finset (Fin n)) : Submodule ℚ (Module.Dual ℚ (Fin n → ℚ)) where
  carrier := {l | ∃ g : Module.Dual K (Fin k → K), ∀ e, OnBase X s e →
    g (weight Y e) = (l e : K)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro l m ⟨g,hg⟩ ⟨f,hf⟩
    exact ⟨g+f, fun e he => by simp [hg e he, hf e he]⟩
  smul_mem' := by
    rintro q l ⟨g,hg⟩
    exact ⟨(q : K) • g, fun e he => by simp [hg e he]⟩

variable {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin k → K} {s : Finset (Fin n)}
  {C : Finset (Fin n) → Prop}

/-- The double annihilator step. A functional killing every locally
undetectable relation is itself realized by a height covector there. -/
theorem realize_test (l : Module.Dual ℚ (Fin n → ℚ))
    (hl : ∀ e, OnBase X s e → ¬ Detects (OnBase X s) Y e → l e = 0) :
    ∃ g : Module.Dual K (Fin k → K), ∀ e, OnBase X s e → g (weight Y e) = (l e : K) := by
  change l ∈ tests X Y s
  by_contra hn
  obtain ⟨F, hF, hv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  obtain ⟨d, rfl⟩ := (Module.evalEquiv ℚ (Fin n → ℚ)).surjective F
  have van (f : Module.Dual ℚ (Fin n → ℚ)) (hf : f ∈ tests X Y s) : f d = 0 := by
    rw [← Submodule.mem_bot ℚ]
    exact hv ▸ (show (Module.evalEquiv ℚ (Fin n → ℚ) d) f ∈
      (tests X Y s).map (Module.evalEquiv ℚ (Fin n → ℚ) d) from ⟨f, hf, rfl⟩)
  have proj (f : Module.Dual ℚ (Fin n → ℚ)) (hf : ∀ e, OnBase X s e → f e = 0) :
      f d = 0 := van f ⟨0, fun e he => by rw [hf e he, Rat.cast_zero, LinearMap.zero_apply]⟩
  have hd : OnBase X s d := by
    refine ⟨fun i hi => proj (LinearMap.proj i) (fun _ he => he.1 i hi), ?_, ?_⟩
    · simpa [combine_apply] using proj (combine (fun _ => (1 : ℚ)))
        (fun _ he => by simpa [combine_apply] using he.2.1)
    · rw [weight_eq_sum]
      ext j
      exact proj ((LinearMap.proj j).comp (combine X)) fun e he => by
        rw [LinearMap.comp_apply, show combine X e = 0 by rw [combine_apply, ← weight_eq_sum, he.2.2],
          map_zero]
  apply hF
  apply hl d hd
  rintro ⟨g, hg, hg'⟩
  obtain ⟨f, hf, _⟩ := avoidFinite (fun _ : Unit => (1 : K)) (fun _ => one_ne_zero)
  let t := f.comp ((g.restrictScalars ℚ).comp (combine Y))
  have ht (e) (he : OnBase X s e) : g (weight Y e) = (t e : K) := by
    obtain ⟨q, hq⟩ := hg e he
    change _ = (f (g (combine Y e)) : K)
    rw [combine_apply, ← weight_eq_sum, hq, project_rat f hf]
  exact hg' (by rw [ht d hd, van t ⟨g, ht⟩, Rat.cast_zero])

/-- Simultaneously separate one surviving relation per set from the joint span. -/
theorem separate_cover
    (gain : ∀ s, C s → ∃ e, OnBase X s e ∧ e ∉ silentSpan X Y C) :
    ∃ r : Fin n → ℚ, ∀ s, C s → ¬ HeightSpan (augmented X r) Y s := by
  let W := silentSpan X Y C
  choose e he hn using fun s : Subtype C => gain s.val s.property
  have ex (s : Subtype C) :
      ∃ f : Module.Dual ℚ (Fin n → ℚ), f ∈ W.dualAnnihilator ∧
        Module.Dual.eval ℚ (Fin n → ℚ) (e s) f ≠ 0 := by
    obtain ⟨f, hf, hv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (hn s) inferInstance
    refine ⟨f, ?_, hf⟩
    rw [Submodule.mem_dualAnnihilator]
    intro d hd
    rw [← Submodule.mem_bot ℚ, ← hv]
    exact ⟨d, hd, rfl⟩
  letI : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
  obtain ⟨l, hl, hl'⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    W.dualAnnihilator (fun s => Module.Dual.eval ℚ (Fin n → ℚ) (e s)) ex
  rw [Submodule.mem_dualAnnihilator] at hl
  let r (i : Fin n) := l (Pi.single i 1)
  have eq (d : Fin n → ℚ) : l d = ∑ i, d i * r i := by
    simpa only [map_sum, map_smul, smul_eq_mul, r] using congrArg l (pi_eq_sum_univ' d)
  refine ⟨r, fun s hs span => ?_⟩
  obtain ⟨g, hg⟩ := realize_test (X := X) (Y := Y) (s := s) l
    (fun d hd hu => hl d (Submodule.subset_span ⟨s, hs, hd, hu⟩))
  have hz : g = 0 := by
    apply span
    intro d hd
    rw [hg d (augmented_base hd), eq, (augmented_weight hd.2.2).2, Rat.cast_zero]
  let t : Subtype C := ⟨s, hs⟩
  have hd := hg (e t) (he t)
  rw [hz, LinearMap.zero_apply] at hd
  exact hl' t (show l (e t) = 0 by exact_mod_cast hd.symm)

/-- Any family of parent sets covering the full height images suffices. -/
def CoversSpan (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K)
    (C : Finset (Fin n) → Prop) : Prop :=
  ∀ s, Active X s → HeightSpan X Y s → ∃ t, C t ∧ s ⊆ t

theorem span_mono {t : Finset (Fin n)} (le : s ⊆ t) (hs : HeightSpan X Y s) :
    HeightSpan X Y t :=
  fun g hg => hs g (fun e he => hg e (he.mono le))

theorem exchange_of_span {Z : Fin n → Fin (k+1) → K}
    (adm : Admissible X Z) (cover : CoversSpan X Z C)
    (gain : ∀ s, C s → ∃ e, OnBase X s e ∧ e ∉ silentSpan X Z C) :
    ∃ (r : Fin n → ℚ) (U : Fin n → Fin k → K), Admissible (augmented X r) U := by
  obtain ⟨r, hr⟩ := separate_cover gain
  refine ⟨r, exchange adm r ?_⟩
  rintro s ⟨w, rfl, hw⟩ hs
  have old : HeightSpan X Z (used w) :=
    fun g hg => hs g (fun e he => hg e (augmented_base he))
  obtain ⟨t, ht, le⟩ := cover _ ⟨w, rfl, (augmented_weight hw).1⟩ old
  exact hr t ht (span_mono le hs)

end Zakharov.Six
