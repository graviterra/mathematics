import TetraStereo.Combinatorics.ReplicationBridge

/-!
The normalized sum is read from countably many rational cuts.
The only replication tests are on pairs of rational thresholds.
-/
noncomputable section
namespace Graviterra.Replication
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {L : Type*} [CompleteLattice L] {R : Rank L}
    {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- Upper rectangles with arbitrarily small slack. Only rational thresholds
are used on the input flags, including for real output thresholds. -/
def sumCut (X Y : ℝ → L) (a : ℝ) : L :=
  ⨅ n : ℕ, ⨆ p : ℚ, ⨆ q : ℚ, ⨆ _ : a - width n ≤ (p:ℝ) + q, X p ⊓ Y q

variable {X Y : ℝ → L}

theorem sumCut_anti (X Y : ℝ → L) : Antitone (sumCut X Y) := by
  intro a b ab
  refine iInf_mono fun n => iSup_mono fun p => iSup_mono fun q => ?_
  refine iSup_le fun h => le_iSup_of_le ?_ le_rfl
  exact le_trans (sub_le_sub ab le_rfl) h

theorem sumCut_lower (hx : Antitone X) (hy : Antitone Y) (a t : ℝ) :
    X t ⊓ Y (a-t) ≤ sumCut X Y a := by
  refine le_iInf fun n => ?_
  have hp := width_pos n
  obtain ⟨p, p₁, p₂⟩ := exists_rat_btwn (show t-width n/2 < t by linarith)
  obtain ⟨q, q₁, q₂⟩ := exists_rat_btwn (show a-t-width n/2 < a-t by linarith)
  exact le_iSup_of_le p (le_iSup_of_le q
    (le_iSup_of_le (show a - width n ≤ (p:ℝ) + q by linarith)
      (inf_le_inf (hx p₂.le) (hy q₂.le))))

/-- Rank continuity on a single marginal suffices for the upper inclusion. -/
theorem sumCut_upper (strict : StrictMono R.r) (hx : Antitone X) (hy : Antitone Y)
    (lim : ∀ t, Tendsto (fun n => R.r (X (t-width n))) atTop (𝓝 (R.r (X t)))) (a t : ℝ) :
    sumCut X Y a ≤ X t ⊔ Y (a-t) := by
  let U := X t ⊔ Y (a-t)
  let W := sumCut X Y a
  have upper (n : ℕ) : W ≤ X (t-width n) ⊔ Y (a-t) := by
    refine iInf_le_of_le n (iSup_le fun p => iSup_le fun q => iSup_le fun h => ?_)
    rcases le_total (t-width n) (p:ℝ) with hp | hp
    · exact inf_le_left.trans ((hx hp).trans le_sup_left)
    · exact inf_le_right.trans ((hy (by linarith : a-t ≤ (q:ℝ))).trans le_sup_right)
  have inc (n : ℕ) : X t ≤ X (t-width n) := hx (sub_le_self _ (width_pos n).le)
  have le : R.r (W ⊔ U) + R.r (X t) ≤ R.r U + R.r (X t) := by
    refine ge_of_tendsto ((lim t).const_add (R.r U)) (Eventually.of_forall fun n => ?_)
    have sub : W ⊔ U ≤ X (t-width n) ⊔ Y (a-t) :=
      sup_le (upper n) (sup_le_sup_right (inc n) _)
    unfold U at *
    linarith [R.mono sub, R.add (X t) (Y (a-t)), R.add (X (t-width n)) (Y (a-t)),
      R.mono (inf_le_inf_right (Y (a-t)) (inc n))]
  have e : W ⊔ U = U := by
    by_contra h
    exact (strict (lt_of_le_of_ne le_sup_right (Ne.symm h))).not_ge
      (le_of_add_le_add_right le)
  exact sup_eq_right.mp e

def canonical (strict : StrictMono R.r) (hx : Antitone X) (hy : Antitone Y)
    (lim : ∀ t, Tendsto (fun n => R.r (X (t-width n))) atTop (𝓝 (R.r (X t)))) :
    SumCuts X Y :=
  ⟨sumCut X Y, sumCut_lower hx hy, sumCut_upper strict hx hy lim⟩

/-- Only a countable family of hit probabilities is needed. -/
def RationalTest (A B : Chart R μ) : Prop :=
  ∀ p q : ℚ, R.r (sumCut A.X B.X (Real.sqrt 2 * p) ⊓ sumCut A.Y B.Y (Real.sqrt 2 * q)) =
    μ.real (Ici (p:ℝ) ×ˢ Ici (q:ℝ))

private theorem between {a b : ℝ} (lt : a < b) :
    ∃ p : ℚ, a < Real.sqrt 2 * p ∧ Real.sqrt 2 * p < b := by
  have hp : 0 < Real.sqrt 2 := by positivity
  obtain ⟨p, e, f⟩ := exists_rat_btwn (div_lt_div_of_pos_right lt hp)
  exact ⟨p, (div_lt_iff₀' hp).mp e, (lt_div_iff₀' hp).mp f⟩

variable {A B : Chart R μ}

theorem rationalLimit (rep : RationalTest A B) (a b : ℝ) :
    Tendsto (fun n => R.r (sumCut A.X B.X (a-width n) ⊓ sumCut A.Y B.Y (b-width n)))
      atTop (𝓝 (μ.real {z | a ≤ Real.sqrt 2*z.1 ∧ b ≤ Real.sqrt 2*z.2})) := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have lim := closedTails μ
    (measurable_const.mul measurable_fst : Measurable (fun z : Plane => Real.sqrt 2*z.1))
    (measurable_const.mul measurable_snd : Measurable (fun z : Plane => Real.sqrt 2*z.2))
    a b (by norm_num : (0:ℝ) < 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
  · intro n
    obtain ⟨p, h₁, h₂⟩ := between (sub_lt_self a (width_pos n))
    obtain ⟨q, h₃, h₄⟩ := between (sub_lt_self b (width_pos n))
    refine le_trans ?_ (R.mono (inf_le_inf (sumCut_anti _ _ h₁.le) (sumCut_anti _ _ h₃.le)))
    rw [rep p q]
    exact measureReal_mono fun z hz => ⟨(le_of_mul_le_mul_left (h₂.le.trans hz.1) hp),
      (le_of_mul_le_mul_left (h₄.le.trans hz.2) hp)⟩
  · intro n
    have pos := width_pos n
    obtain ⟨p, h₁, h₂⟩ := between (show a-2*width n < a-width n by linarith)
    obtain ⟨q, h₃, h₄⟩ := between (show b-2*width n < b-width n by linarith)
    refine le_trans (R.mono (inf_le_inf (sumCut_anti _ _ h₂.le) (sumCut_anti _ _ h₄.le))) ?_
    rw [rep p q]
    exact measureReal_mono fun z hz =>
      ⟨h₁.le.trans (mul_le_mul_of_nonneg_left hz.1 hp.le),
       h₃.le.trans (mul_le_mul_of_nonneg_left hz.2 hp.le)⟩

theorem replicatedTails (boxes : Boxes A B) (strict : StrictMono R.r) (rep : RationalTest A B) :
    TailReplication μ := by
  have lx (t : ℝ) : Tendsto (fun n => R.r (A.X (t-width n))) atTop (𝓝 (R.r (A.X t))) := by
    simp_rw [A.xmass]
    simpa only [one_mul] using closedTail μ measurable_fst t zero_lt_one
  have ly (t : ℝ) : Tendsto (fun n => R.r (A.Y (t-width n))) atTop (𝓝 (R.r (A.Y t))) := by
    simp_rw [A.ymass]
    simpa only [one_mul] using closedTail μ measurable_snd t zero_lt_one
  let S := canonical strict A.xanti B.xanti lx
  let T := canonical strict A.yanti B.yanti ly
  have hp : 0 < Real.sqrt 2 := by positivity
  intro a b
  have eq := convolutionRank boxes strict S T _ _ (rationalLimit rep (Real.sqrt 2*a) (Real.sqrt 2*b))
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top (μ.prod μ) _)).mp
  simp only [le_inv_mul_iff₀ hp]
  simpa only [Measure.real, mul_le_mul_iff_right₀ hp, across] using eq

/-- Rank replication for two copies on rational cuts forces the full Gaussian
joint law, even if either marginal has atoms. -/
theorem gaussianOfRationalTest (boxes : Boxes A B) (strict : StrictMono R.r)
    (rep : RationalTest A B) (hx : MemLp Prod.fst 2 μ) (hy : MemLp Prod.snd 2 μ) :
    IsGaussian μ :=
  gaussianPair (replicatedTails boxes strict rep) hx hy

end Graviterra.Replication
#print axioms Graviterra.Replication.sumCut_lower
#print axioms Graviterra.Replication.sumCut_upper
#print axioms Graviterra.Replication.rationalLimit
#print axioms Graviterra.Replication.replicatedTails
#print axioms Graviterra.Replication.gaussianOfRationalTest
