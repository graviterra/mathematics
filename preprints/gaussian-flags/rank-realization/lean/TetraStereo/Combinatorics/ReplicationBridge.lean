import TetraStereo.Combinatorics.ReplicationGrid

/-!
Two-copy replication of *ranks* implies two-copy replication of the
bivariate probability measure. The only facts used about each sum cut are
the two inclusions for complementary score thresholds. Strict and inclusive
boundaries are separated so atoms on either axis cause no loss.
-/
noncomputable section
namespace Graviterra.Replication
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

variable {L : Type*} [Lattice L] {R : Rank L}
    {μ : Measure Plane} [IsProbabilityMeasure μ]

/-- Cut of an unnormalized sum. At each complementary pair of thresholds,
the meet is sufficient and the join necessary. -/
structure SumCuts (X Y : ℝ → L) where
  cut : ℝ → L
  lower : ∀ a t, X t ⊓ Y (a-t) ≤ cut a
  upper : ∀ a t, cut a ≤ X t ⊔ Y (a-t)

def across (Z : Plane → ℝ) (z : Copies) := Z z.1 + Z z.2

/-- A scalar upper estimate from the join inclusion. The lost rank in
each strip pays for second scores that are too small. -/
theorem upper {X Y : ℝ → L} (S : SumCuts X Y) (Z : Plane → ℝ)
    (m : Measurable Z) (anti : Antitone X)
    (hx : ∀ p, R.r (X p) = μ.real {z | p ≤ Z z})
    (hy : ∀ q, R.r (Y q) = μ.real {z | q ≤ Z z})
    (boxes : ∀ p q, R.r (X p ⊓ Y q) = R.r (X p) * R.r (Y q))
    {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    R.r (S.cut a) ≤ (μ.prod μ).real {z | a-δ ≤ across Z z} := by
  let E := {z | a-δ ≤ across Z z}
  have mg (p : ℝ) : MeasurableSet {z | p ≤ Z z} := measurableSet_le measurable_const m
  have mg' : MeasurableSet E :=
    measurableSet_le measurable_const ((m.comp measurable_fst).add (m.comp measurable_snd))
  have cmp := measureReal_add_measureReal_compl (μ := μ.prod μ) mg'
  rw [probReal_univ] at cmp
  suffices bound : (μ.prod μ).real Eᶜ ≤ 1 - R.r (S.cut a) by
    change R.r (S.cut a) ≤ (μ.prod μ).real E
    linarith
  refine cover _ _ (fun z => Z z.1) (fun p => R.r (X p ⊔ S.cut a) - R.r (S.cut a))
    hδ (fun _ => sub_nonneg.mpr (R.mono le_sup_right))
    (fun _ => sub_le_sub (R.le_one _) le_rfl) ?_
  intro p
  let q := a-(p+δ)
  let U := {z | p ≤ Z z}
  let V := {z | p+δ ≤ Z z}
  let T := {z | q ≤ Z z}
  have subset : V ⊆ U := fun z hz => le_trans (by linarith : p ≤ p+δ) hz
  have inc : band (fun z => Z z.1) p (p+δ) Eᶜ ⊆ (U \ V) ×ˢ Tᶜ := by
    rintro z ⟨e, pz, zp⟩
    exact ⟨⟨pz, not_le.mpr zp⟩, fun bad => e (by
      change a-δ ≤ Z z.1 + Z z.2
      change a-(p+δ) ≤ Z z.2 at bad
      linarith)⟩
  have b := measureReal_mono (μ := μ.prod μ) inc
  rw [measureReal_prod_prod] at b
  have left := measureReal_inter_add_diff (μ := μ) (s := U) (mg (p+δ))
  rw [Set.inter_eq_self_of_subset_right subset, ← hx, ← hx] at left
  have right := measureReal_add_measureReal_compl (μ := μ) (mg q)
  rw [probReal_univ, ← hy] at right
  have h1 := S.upper a (p+δ)
  have h2 : X (p+δ) ≤ X p := anti (by linarith)
  have bound : X (p+δ) ⊔ S.cut a ≤ X (p+δ) ⊔ Y q := sup_le le_sup_left h1
  have add := R.add (X p) (X (p+δ) ⊔ S.cut a)
  rw [← sup_assoc, sup_eq_left.mpr h2] at add
  have bound' := R.mono (inf_le_inf_left (X p) bound)
  have hi : X p ⊔ (X (p+δ) ⊔ Y q) = X p ⊔ Y q := by
    rw [← sup_assoc, sup_eq_left.mpr h2]
  have e := R.add (X p) (X (p+δ) ⊔ Y q)
  rw [hi] at e
  have e₁ := R.add (X p) (Y q)
  have e₂ := R.add (X (p+δ)) (Y q)
  rw [boxes] at e₁ e₂
  change R.r (X (p+δ)) + μ.real (U \ V) = R.r (X p) at left
  change R.r (Y q) + μ.real Tᶜ = 1 at right
  rw [show μ.real (U \ V) = R.r (X p) - R.r (X (p+δ)) by linarith,
      show μ.real Tᶜ = 1 - R.r (Y q) by linarith] at b
  linarith

variable {A B : Chart R μ}

theorem lowerBoth (boxes : Boxes A B) (S : SumCuts A.X B.X) (T : SumCuts A.Y B.Y)
    {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    (μ.prod μ).real {z | a ≤ across Prod.fst z ∧ b ≤ across Prod.snd z}
      ≤ R.r (S.cut (a-δ) ⊓ T.cut (b-δ)) := by
  refine rectangleBudget boxes _ _ hδ fun p q => ?_
  let u := a-δ-p
  let v := b-δ-q
  refine ⟨B.X u ⊓ B.Y v, _, .inf (.fst _) (.snd _), B.joint u v, ?_, ?_⟩
  · unfold Chart.slice
    rw [inf_inf_inf_comm]
    exact inf_le_inf (S.lower _ _) (T.lower _ _)
  · rintro z ⟨hx, hy⟩ h₁ h₂
    change a ≤ z.1.1 + z.2.1 at hx
    change b ≤ z.1.2 + z.2.2 at hy
    change a-δ-p ≤ z.2.1 ∧ b-δ-q ≤ z.2.2
    constructor <;> linarith

theorem lowerEither (boxes : Boxes A B) (strict : StrictMono R.r)
    (S : SumCuts A.X B.X) (T : SumCuts A.Y B.Y) {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    (μ.prod μ).real ({z | a ≤ across Prod.fst z} ∪ {z | b ≤ across Prod.snd z})
      ≤ R.r (S.cut (a-δ) ⊔ T.cut (b-δ)) := by
  refine rectangleBudget boxes _ _ hδ fun p q => ?_
  let u := a-δ-p
  let v := b-δ-q
  let H := {z : Plane | u ≤ z.1} ∪ {z : Plane | v ≤ z.2}
  refine ⟨B.X u ⊔ B.Y v, H, .sup (.fst _) (.snd _), ?_, ?_, ?_⟩
  · have e := R.add (B.X u) (B.Y v)
    rw [B.xmass, B.ymass, B.joint] at e
    have m : MeasurableSet {z : Plane | v ≤ z.2} :=
      measurableSet_le measurable_const measurable_snd
    have f := measureReal_union_add_inter (μ := μ) (s := {z : Plane | u ≤ z.1}) m
    exact add_right_cancel (e.trans f.symm)
  · rw [Chart.slice, Rank.distribute boxes (.inf (.fst p) (.snd q)) (.fst u) (.snd v) strict]
    exact sup_le_sup ((inf_le_inf_right _ inf_le_left).trans (S.lower _ _))
      ((inf_le_inf_right _ inf_le_right).trans (T.lower _ _))
  · rintro z (hx | hy) h₁ h₂
    · change a ≤ z.1.1 + z.2.1 at hx
      exact Or.inl (by change a-δ-p ≤ z.2.1; linarith)
    · change b ≤ z.1.2 + z.2.2 at hy
      exact Or.inr (by change b-δ-q ≤ z.2.2; linarith)

section Continuity
variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsFiniteMeasure ν]

def width (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

/-- Left approximation keeps all mass on the two boundary lines. -/
theorem closedTails {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (a b : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n => ν.real {z | a-k*width n ≤ X z ∧ b-k*width n ≤ Y z})
      atTop (𝓝 (ν.real {z | a ≤ X z ∧ b ≤ Y z})) := by
  let H (n : ℕ) := {z | a-k*width n ≤ X z ∧ b-k*width n ≤ Y z}
  have anti : Antitone H := by
    intro i j hij z hz
    have w : width j ≤ width i := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast add_le_add_left hij (1:ℕ))
    exact ⟨le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left w hk.le) a) hz.1,
      le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left w hk.le) b) hz.2⟩
  have eq : (⋂ n, H n) = {z | a ≤ X z ∧ b ≤ Y z} := by
    ext z
    rw [mem_iInter]
    constructor
    · intro h
      have lim : Tendsto (fun n => k * width n) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul k
      have c (x : ℝ) : Tendsto (fun n => x - k * width n) atTop (𝓝 x) := by
        simpa using lim.const_sub x
      exact ⟨le_of_tendsto (c a) (Eventually.of_forall fun n => (h n).1),
        le_of_tendsto (c b) (Eventually.of_forall fun n => (h n).2)⟩
    · intro h n
      exact ⟨(sub_le_self _ (mul_pos hk (width_pos n)).le).trans h.1,
        (sub_le_self _ (mul_pos hk (width_pos n)).le).trans h.2⟩
  have mh (n : ℕ) : MeasurableSet (H n) :=
    (measurableSet_le measurable_const hx).inter (measurableSet_le measurable_const hy)
  have lim := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (mh n).nullMeasurableSet) anti ⟨0, measure_ne_top ν _⟩
  rw [eq] at lim
  exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp lim

theorem closedTail {X : Ω → ℝ} (hx : Measurable X) (a : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n => ν.real {z | a-k*width n ≤ X z}) atTop
      (𝓝 (ν.real {z | a ≤ X z})) := by
  simpa only [and_self] using closedTails ν hx hx a a hk

end Continuity

/-- Exact convolution law for the intersection of the two summed flags.
The strict rank hypothesis follows from dimension axiom (D4). -/
theorem convolutionRank (boxes : Boxes A B) (strict : StrictMono R.r)
    (S : SumCuts A.X B.X) (T : SumCuts A.Y B.Y)
    (a b : ℝ) {d : ℝ}
    (lim : Tendsto (fun n => R.r (S.cut (a-width n) ⊓ T.cut (b-width n)))
      atTop (𝓝 d)) :
    d = (μ.prod μ).real {z | a ≤ across Prod.fst z ∧ b ≤ across Prod.snd z} := by
  let X := across Prod.fst
  let Y := across Prod.snd
  let U := {z | a ≤ X z}
  let V := {z | b ≤ Y z}
  have mx : Measurable X := by unfold X across; fun_prop
  have my : Measurable Y := by unfold Y across; fun_prop
  have mv : MeasurableSet V := measurableSet_le measurable_const my
  have hx := closedTail (μ.prod μ) mx a (by norm_num : (0:ℝ) < 2)
  have hy := closedTail (μ.prod μ) my b (by norm_num : (0:ℝ) < 2)
  have c := (hx.add hy).sub_const ((μ.prod μ).real (U ∪ V))
  have eq : (μ.prod μ).real U + (μ.prod μ).real V - (μ.prod μ).real (U ∪ V)
      = (μ.prod μ).real (U ∩ V) := by
    linarith [measureReal_union_add_inter (μ := μ.prod μ) (s := U) mv]
  apply le_antisymm
  · refine le_trans (le_of_tendsto_of_tendsto lim c ?_) eq.le
    refine Eventually.of_forall fun n => ?_
    have x := upper S Prod.fst measurable_fst A.xanti A.xmass B.xmass
      (fun p q => boxes (.fst p) (.fst q)) (width_pos n) (a-width n)
    have y := upper T Prod.snd measurable_snd A.yanti A.ymass B.ymass
      (fun p q => boxes (.snd p) (.snd q)) (width_pos n) (b-width n)
    rw [show a-width n-width n = a-2*width n by ring] at x
    rw [show b-width n-width n = b-2*width n by ring] at y
    have union := lowerEither boxes strict S T (width_pos n) a b
    exact (le_sub_iff_add_le.mpr ((add_le_add_right union _).trans
      (by rw [add_comm, R.add]; exact add_le_add x y)))
  · exact ge_of_tendsto lim (Eventually.of_forall fun n =>
      lowerBoth boxes S T (width_pos n) a b)

/-- A rank identity for two signed charts. The cuts on the left are
unnormalized, so their thresholds are scaled on the right. -/
def ReplicatedRanks (A B : Chart R μ) (S : SumCuts A.X B.X) (T : SumCuts A.Y B.Y) : Prop :=
  ∀ a b, R.r (S.cut a ⊓ T.cut b) =
    μ.real {z | a ≤ Real.sqrt 2 * z.1 ∧ b ≤ Real.sqrt 2 * z.2}

theorem tailReplication (boxes : Boxes A B) (strict : StrictMono R.r)
    (S : SumCuts A.X B.X) (T : SumCuts A.Y B.Y) (rep : ReplicatedRanks A B S T) :
    TailReplication μ := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have eq (s t : ℝ) :
      μ.real {z | s ≤ Real.sqrt 2 * z.1 ∧ t ≤ Real.sqrt 2 * z.2} =
      (μ.prod μ).real {z | s ≤ across Prod.fst z ∧ t ≤ across Prod.snd z} := by
    refine convolutionRank boxes strict S T _ _ ?_
    unfold ReplicatedRanks at rep
    simp_rw [rep]
    simpa only [one_mul] using closedTails μ
      (measurable_const.mul measurable_fst : Measurable (fun z : Plane => Real.sqrt 2 * z.1))
      (measurable_const.mul measurable_snd : Measurable (fun z : Plane => Real.sqrt 2 * z.2))
      s t zero_lt_one
  intro a b
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top (μ.prod μ) _)).mp
  simp only [le_inv_mul_iff₀ hp]
  simpa only [Measure.real, mul_le_mul_iff_right₀ hp, across] using
    eq (Real.sqrt 2 * a) (Real.sqrt 2 * b)

theorem gaussianOfRanks (boxes : Boxes A B) (strict : StrictMono R.r)
    (S : SumCuts A.X B.X) (T : SumCuts A.Y B.Y) (rep : ReplicatedRanks A B S T)
    (hx : MemLp Prod.fst 2 μ) (hy : MemLp Prod.snd 2 μ) : IsGaussian μ :=
  gaussianPair (tailReplication boxes strict S T rep) hx hy

end Graviterra.Replication

#print axioms Graviterra.Replication.upper
#print axioms Graviterra.Replication.lowerBoth
#print axioms Graviterra.Replication.lowerEither
#print axioms Graviterra.Replication.closedTails
#print axioms Graviterra.Replication.convolutionRank
#print axioms Graviterra.Replication.tailReplication
#print axioms Graviterra.Replication.gaussianOfRanks
