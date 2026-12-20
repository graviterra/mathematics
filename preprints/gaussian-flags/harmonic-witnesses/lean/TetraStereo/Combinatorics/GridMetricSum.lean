import TetraStereo.Combinatorics.ReplicationCuts
import TetraStereo.Combinatorics.RankDirected

/-!
# Exact metric interpolation by rational rectangles

For two decreasing flags in a complete rank lattice, the grid sum has the
law of the sum under their own two-flag law. Both endpoint joint laws
follow as well. The proof slices one coordinate. It allows boundary atoms,
requires no independence and uses only sequential continuity from above.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory Set Replication
open scoped Topology
noncomputable section

variable {L : Type*} [CompleteLattice L] {R : Rank L}

/-- Proportion of a strip which is certainly inside the cut. -/
lemma stripLower {A B W V : L} (sub : B ≤ A) (ok : A ⊓ V ≤ W) :
    R.r (A ⊓ V) - R.r (B ⊓ V) ≤ R.r (A ⊓ W) - R.r (B ⊓ W) := by
  have d : (B ⊓ W) ⊔ (A ⊓ V) ≤ A ⊓ W :=
    sup_le (inf_le_inf_right _ sub) (le_inf inf_le_left ok)
  have e := R.add (B ⊓ W) (A ⊓ V)
  rw [inf_assoc, inf_eq_right.mpr ok, ← inf_assoc, inf_eq_left.mpr sub] at e
  linarith [R.mono d]

/-- Proportion of a strip which could possibly be inside the cut. -/
lemma stripUpper {A B W V : L} (sub : B ≤ A) (ok : W ≤ B ⊔ V) :
    R.r (A ⊓ W) - R.r (B ⊓ W) ≤ R.r (A ⊓ V) - R.r (B ⊓ V) := by
  have d : B ⊔ (A ⊓ W) ≤ A ⊓ (B ⊔ V) :=
    sup_le (le_inf sub le_sup_left) (inf_le_inf_left _ ok)
  have e := R.add B (A ⊓ W)
  rw [← inf_assoc, inf_eq_left.mpr sub] at e
  have u := R.add A (B ⊔ V)
  rw [← sup_assoc, sup_eq_left.mpr sub] at u
  linarith [R.mono d, R.add A V, R.add B V]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : ℝ → L} {x y : Ω → ℝ}

lemma positiveCover (hx : Antitone X) (mx : Measurable x) (my : Measurable y)
    (joint : ∀ p q, R.r (X p ⊓ Y q) = μ.real {z | p ≤ x z ∧ q ≤ y z})
    {W : L} {δ : ℝ} (hδ : 0 < δ) (E : Set Ω)
    (fit : ∀ p, ∃ q, X p ⊓ Y q ≤ W ∧ ∀ z ∈ E, x z < p+δ → q ≤ y z) :
    μ.real E ≤ R.r W := by
  refine cover _ E x (fun p => R.r (X p ⊓ W)) hδ
    (fun _ => R.nonneg _) (fun _ => R.mono inf_le_right) fun p => ?_
  obtain ⟨q,hq,k⟩ := fit p
  have le : p ≤ p+δ := by linarith
  refine le_trans ?_ (stripLower (R := R) (hx le) hq)
  rw [joint, joint, ← measureReal_diff
    (show {z | p+δ ≤ x z ∧ q ≤ y z} ⊆ {z | p ≤ x z ∧ q ≤ y z}
      from fun _ hz => ⟨le.trans hz.1,hz.2⟩)
    ((measurableSet_le measurable_const mx).inter (measurableSet_le measurable_const my))]
  exact measureReal_mono fun z hz => ⟨⟨hz.2.1,k z hz.1 hz.2.2⟩,fun h => hz.2.2.not_ge h.1⟩

lemma negativeCover (hx : Antitone X) (mx : Measurable x) (my : Measurable y)
    (mass : ∀ p, R.r (X p) = μ.real {z | p ≤ x z})
    (joint : ∀ p q, R.r (X p ⊓ Y q) = μ.real {z | p ≤ x z ∧ q ≤ y z})
    {W : L} {δ : ℝ} (hδ : 0 < δ) (E : Set Ω)
    (fit : ∀ p, ∃ q, W ≤ X (p+δ) ⊔ Y q ∧ ∀ z ∈ E, p ≤ x z → y z < q) :
    μ.real E ≤ 1 - R.r W := by
  refine cover _ E x (fun p => R.r (X p ⊔ W) - R.r W) hδ
    (fun _ => sub_nonneg.mpr (R.mono le_sup_right))
    (fun _ => sub_le_sub (R.le_one _) le_rfl) fun p => ?_
  obtain ⟨q,hq,k⟩ := fit p
  have le : p ≤ p+δ := by linarith
  let F (t : ℝ) := {z | t ≤ x z ∧ y z < q}
  have mf (t : ℝ) : MeasurableSet (F t) :=
    (measurableSet_le measurable_const mx).inter (measurableSet_lt my measurable_const)
  have eq (t : ℝ) : μ.real (F t) = R.r (X t) - R.r (X t ⊓ Y q) := by
    rw [mass,joint,← measureReal_diff (show {z | t ≤ x z ∧ q ≤ y z} ⊆ {z | t ≤ x z}
      from fun _ hz => hz.1)
      ((measurableSet_le measurable_const mx).inter (measurableSet_le measurable_const my))]
    congr 1
    ext z
    simp only [F, mem_setOf_eq, mem_diff]
    grind
  have bound : band x p (p+δ) E ⊆ F p \ F (p+δ) :=
    fun z hz => ⟨⟨hz.2.1,k z hz.1 hz.2.1⟩,fun h => hz.2.2.not_ge h.1⟩
  refine (measureReal_mono bound).trans ?_
  rw [measureReal_diff (show F (p+δ) ⊆ F p from fun _ hz => ⟨le.trans hz.1,hz.2⟩) (mf _), eq, eq]
  linarith [stripUpper (R := R) (hx le) hq, R.add (X p) W, R.add (X (p+δ)) W]


/-- The outer meet in the grid definition retains boundary atoms.
An unrelaxed sup over strict rectangles would not have this property. -/
theorem leftGrid (X Y : ℝ → L) (a : ℝ) :
    (⨅ n, sumCut X Y (a - width n)) = sumCut X Y a := by
  apply le_antisymm
  · refine le_iInf fun n => ?_
    obtain ⟨m,hm⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (half_pos (width_pos n)))).exists
    change width m < width n / 2 at hm
    refine iInf_le_of_le m (iInf_le_of_le m (iSup_le fun p =>
      iSup_le fun q => iSup_le fun h => ?_))
    exact le_iSup_of_le p (le_iSup_of_le q
      (le_iSup_of_le (show a-width n ≤ (p:ℝ)+q by linarith) le_rfl))
  · exact le_iInf fun n => sumCut_anti _ _ (sub_le_self _ (width_pos n).le)

theorem leftRank (strict : StrictMono R.r) (down : RankDirected.Descending R.r)
    (X Y : ℝ → L) (a : ℝ) (V : L) :
    Tendsto (fun n => R.r (sumCut X Y (a-width n) ⊓ V)) atTop
      (𝓝 (R.r (sumCut X Y a ⊓ V))) := by
  have anti : Antitone (fun n => sumCut X Y (a-width n) ⊓ V) := by
    intro i j hij
    have w : width j ≤ width i := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast add_le_add_left hij (1:ℕ))
    exact inf_le_inf_right _ (sumCut_anti _ _ (sub_le_sub_left w _))
  have h := RankDirected.tendsto_iInf strict down anti
  rw [← iInf_inf, leftGrid] at h
  exact h

/-- Add scores inside one joint law and optionally retain a threshold on
the second endpoint. The event for that endpoint may also be unrestricted. -/
private theorem constrained (strict : StrictMono R.r) (down : RankDirected.Descending R.r)
    (hx : Antitone X) (hy : Antitone Y) (mx : Measurable x) (my : Measurable y)
    (mass : ∀ p, R.r (X p) = μ.real {z | p ≤ x z})
    (joint : ∀ p q, R.r (X p ⊓ Y q) = μ.real {z | p ≤ x z ∧ q ≤ y z})
    (a : ℝ) (V : L) (v : Ω → ℝ) (mv : Measurable v) (u : ℝ)
    (cap : ∀ t, ∃ q, (q = t ∨ Y q = V) ∧ Y q = Y t ⊓ V ∧
        ∀ z, q ≤ y z ↔ t ≤ y z ∧ u ≤ v z) :
    R.r (sumCut X Y a ⊓ V) = μ.real {z | a ≤ x z + y z ∧ u ≤ v z} := by
  apply le_antisymm
  · have lim (t : ℝ) :
        Tendsto (fun n => R.r (X (t-width n))) atTop (𝓝 (R.r (X t))) := by
      simp_rw [mass]
      simpa only [one_mul] using closedTail μ mx t zero_lt_one
    apply ge_of_tendsto' (closedTails μ (mx.add my) mv a u zero_lt_one)
    intro n
    let E := {z | a-1*width n ≤ x z + y z ∧ u-1*width n ≤ v z}
    have me : MeasurableSet E :=
      (measurableSet_le measurable_const (mx.add my)).inter (measurableSet_le measurable_const mv)
    have ht : μ.real Eᶜ ≤ 1 - R.r (sumCut X Y a ⊓ V) := by
      apply negativeCover hx mx my mass joint (width_pos n)
      intro p
      obtain ⟨q,hq,_,test⟩ := cap (a-(p+width n))
      refine ⟨q,?_,?_⟩
      · rcases hq with rfl|e
        · exact inf_le_left.trans (sumCut_upper strict hx hy lim a _)
        · rw [e]
          exact inf_le_right.trans le_sup_right
      · intro z hz hp
        apply lt_of_not_ge
        intro bad
        obtain ⟨k,k'⟩ := (test z).mp bad
        exact hz ⟨by linarith, by linarith [width_pos n]⟩
    have c := measureReal_add_measureReal_compl (μ := μ) me
    rw [probReal_univ] at c
    change R.r (sumCut X Y a ⊓ V) ≤ μ.real E
    linarith
  · apply ge_of_tendsto' (leftRank strict down X Y a V)
    intro n
    apply positiveCover hx mx my joint (width_pos n)
    intro p
    obtain ⟨q,_,e,test⟩ := cap (a-width n-p)
    refine ⟨q,?_,?_⟩
    · rw [e, ← inf_assoc]
      exact inf_le_inf_right _ (sumCut_lower hx hy _ _)
    · rintro z ⟨h,k⟩ hp
      exact (test z).mpr ⟨by linarith,k⟩


section
variable (strict : StrictMono R.r) (down : RankDirected.Descending R.r)
    (hx : Antitone X) (hy : Antitone Y) (mx : Measurable x) (my : Measurable y)
    (mass : ∀ p, R.r (X p) = μ.real {z | p ≤ x z})
    (joint : ∀ p q, R.r (X p ⊓ Y q) = μ.real {z | p ≤ x z ∧ q ≤ y z})

include strict down hx hy mx my mass joint

theorem sumRank (a : ℝ) :
    R.r (sumCut X Y a) = μ.real {z | a ≤ x z + y z} := by
  simpa using constrained strict down hx hy mx my mass joint a ⊤ (fun _ => 0)
    measurable_const 0 (fun t => ⟨t, .inl rfl, by simp, by simp⟩)

theorem sumRankRight (a b : ℝ) :
    R.r (sumCut X Y a ⊓ Y b) = μ.real {z | a ≤ x z + y z ∧ b ≤ y z} := by
  apply constrained strict down hx hy mx my mass joint a (Y b) y my b
  intro t
  rcases le_total t b with e|e
  · exact ⟨b,.inr rfl,(inf_eq_right.mpr (hy e)).symm, fun _ =>
      ⟨fun h => ⟨e.trans h,h⟩,fun h => h.2⟩⟩
  · exact ⟨t,.inl rfl,(inf_eq_left.mpr (hy e)).symm,fun _ =>
      ⟨fun h => ⟨h,e.trans h⟩,fun h => h.1⟩⟩

end

theorem sumComm (X Y : ℝ → L) (a : ℝ) : sumCut X Y a = sumCut Y X a := by
  have le (F G : ℝ → L) : sumCut F G a ≤ sumCut G F a := by
    refine iInf_mono fun n => iSup_le fun p => iSup_le fun q => iSup_le fun h => ?_
    refine le_iSup_of_le q (le_iSup_of_le p (le_iSup_of_le ?_ ?_))
    · rwa [add_comm (q:ℝ)]
    · exact le_of_eq (inf_comm _ _)
  exact le_antisymm (le X Y) (le Y X)

theorem sumRankLeft (strict : StrictMono R.r) (down : RankDirected.Descending R.r)
    (hx : Antitone X) (hy : Antitone Y) (mx : Measurable x) (my : Measurable y)
    (mass : ∀ p, R.r (Y p) = μ.real {z | p ≤ y z})
    (joint : ∀ p q, R.r (X p ⊓ Y q) = μ.real {z | p ≤ x z ∧ q ≤ y z})
    (a b : ℝ) :
    R.r (sumCut X Y a ⊓ X b) = μ.real {z | a ≤ x z + y z ∧ b ≤ x z} := by
  have h (p q) : R.r (Y p ⊓ X q) = μ.real {z | p ≤ y z ∧ q ≤ x z} := by
    rw [inf_comm,joint]
    congr 1; ext; exact and_comm
  rw [sumComm,sumRankRight strict down hy hx my mx mass h]
  congr 1; ext; simp [add_comm]

#print axioms leftRank
#print axioms sumRank
#print axioms sumRankRight
#print axioms sumRankLeft

end
end Graviterra.GridMetric
