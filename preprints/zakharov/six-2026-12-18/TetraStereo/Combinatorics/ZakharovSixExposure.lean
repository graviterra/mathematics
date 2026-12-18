import TetraStereo.Combinatorics.ZakharovSixDirectional
import TetraStereo.Combinatorics.ZakharovSixFlats

/-!
# A linear test using only comparisons exposed to a chosen subspace

The gain on a parent must detect a relation invisible to every reading
that ignores V. Other parents need not enter the linear system at all.
-/

noncomputable section
namespace Zakharov.Six

variable {K : Type} [Field K] [CharZero K] {n m h k : ℕ}
  {X : Fin n → Fin h → ℚ} {Y : Fin n → Fin (k+1) → K}
  {V : Submodule K (Fin (k+1) → K)} {C : Finset (Fin n) → Prop}

theorem Exposed.forget {r : Fin n → ℚ} {w : Comparison (Fin n)}
    (hw : Exposed (augmented X r) Y V w) : Exposed X Y V w := by
  refine ⟨(augmented_weight hw.1).1, fun g hg => hw.2.1 g (fun d hd =>
    hg d (augmented_base hd)), ?_⟩
  rintro ⟨g,hg,hq,hd⟩
  exact hw.2.2 ⟨g,hg,fun e he => hq e (augmented_base he),hd⟩

/-- A parent can use a relation other than the mixed difference.
Its image in the joint quotient must survive, and the old detectors
that vanish on V must all miss it. -/
def GainOff (X : Fin n → Fin h → ℚ) (Y : Fin n → Fin k → K)
    (V : Submodule K (Fin k → K)) (C : Finset (Fin n) → Prop) (s : Finset (Fin n)) : Prop :=
  ∃ d, OnBase X s d ∧ ¬ DetectsOff X Y s V d ∧ d ∉ silentSpan X Y C

theorem separate_exposed (gain : ∀ s, C s → GainOff X Y V C s) :
    ∃ r : Fin n → ℚ, ∀ s, C s → ¬ Reaches (augmented X r) Y s V := by
  let W := silentSpan X Y C
  choose e he hm hn using fun s : Subtype C => gain s.val s.property
  have nz (s : Subtype C) : W.mkQ (e s) ≠ 0 := by
    exact fun h => hn s ((Submodule.Quotient.mk_eq_zero W).mp h)
  letI : Infinite ℚ := Infinite.of_injective (fun n : ℕ => (n : ℚ)) Nat.cast_injective
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (fun s => W.mkQ (e s)) nz
  let l := f.comp W.mkQ
  let r (i : Fin n) := l (Pi.single i 1)
  have eq (d : Fin n → ℚ) : l d = ∑ i, d i * r i := by
    simpa only [map_sum, map_smul, smul_eq_mul, r] using congrArg l (pi_eq_sum_univ' d)
  refine ⟨r, fun s hs reaches => ?_⟩
  obtain ⟨g,hg⟩ := realize_test (X := X) (Y := Y) (s := s) l (by
    intro d hd hu
    have h : W.mkQ d = 0 := (Submodule.Quotient.mk_eq_zero W).mpr
      (Submodule.subset_span ⟨s,hs,hd,hu⟩)
    exact (congrArg f h).trans (map_zero f))
  let t : Subtype C := ⟨s,hs⟩
  apply hm t
  refine ⟨g, reaches g ?_, fun d hd => ⟨l d,hg d hd⟩, ?_⟩
  · intro d hd
    rw [hg d (augmented_base hd), eq, (augmented_weight hd.2.2).2, Rat.cast_zero]
  rw [hg _ (he t)]
  exact_mod_cast (show l (e t) ≠ 0 from hf t)

/-- The cover is required only for exposed comparisons. -/
theorem exchange_exposed (adm : Admissible X Y) (hv : V ≠ ⊥)
    (cover : ∀ w, Exposed X Y V w → ∃ s, C s ∧ used w ⊆ s)
    (gain : ∀ s, C s → GainOff X Y V C s) :
    ∃ (r : Fin n → ℚ) (U : Fin n → Fin k → K), Admissible (augmented X r) U := by
  obtain ⟨r,hr⟩ := separate_exposed gain
  have a : Admissible (augmented X r) Y := restrict_base adm (fun _ _ h => augmented_base h)
  have safe (w) (hw : Exposed (augmented X r) Y V w) : False := by
    obtain ⟨s,hs,le⟩ := cover w hw.forget
    exact hr s hs (fun g hg => hw.2.1 g (fun d hd => hg d (hd.mono le)))
  obtain ⟨_,_,_,P,_,ha⟩ := compress_inside a hv safe
  exact ⟨r, P ∘ Y, ha⟩

theorem Peak.dependent_off (p : Peak K n h k) (adm : Admissible X Y)
    (hv : V ≠ ⊥) (cover : ∀ w, Exposed X Y V w → ∃ s, C s ∧ used w ⊆ s) :
    ∃ s, C s ∧ ∀ d, OnBase X s d → ¬ DetectsOff X Y s V d → d ∈ silentSpan X Y C := by
  by_contra! he
  have gain (s) (hs : C s) : GainOff X Y V C s := he s hs
  obtain ⟨_,_,ha⟩ := exchange_exposed adm hv cover gain
  exact p.higher ⟨_,_,ha⟩

/-- Every sufficiently large sublist has an actual exposed comparison
for every nonzero V, independently of maximality of the projection. -/
theorem PrimeModel.exposed_on (M : PrimeModel K) (st : Stable (h+k))
    (adm : Admissible X Y) (e : Fin m ↪ Fin n) (hm : L (h+k) < m) (hv : V ≠ ⊥) :
    ∃ w, Exposed (X ∘ e) (Y ∘ e) V w := by
  by_contra! safe
  obtain ⟨_,_,_,_,_,ha⟩ := compress_inside (adm.restrict e) hv safe
  exact hm.not_ge (M.bound_admissible st ha)

end Zakharov.Six
