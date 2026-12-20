import TetraStereo.Combinatorics.SeedAddition

/-! A finite row of paired independent readings. The recurrence fixes
the probability law. The cuts field also requires that the geometric
pair realize that law at every real threshold. Base.slots later derives
both requirements from a fixed geometry. Negative coefficients in the
second position can encode the opposite reading. -/
namespace Graviterra.Seed
open RankForcing Harmonic MeasureTheory Set
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
  {T : Table U W} {μ : Measure ℝ} [IsProbabilityMeasure μ]
  {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι → ℝ}
  {F G : Flag U}

/-- A rank measure of a pair has the correct marginal and joint cuts. -/
structure Measures (T : Table U W) (F G : Flag U) (L : Measure Plane) : Prop where
  left : ∀ p, T.r (F p) = L.real {z | p ≤ z.1}
  right : ∀ p, T.r (G p) = L.real {z | p ≤ z.2}
  both : ∀ p q, T.r (T.meet (F p) (G q)) = L.real {z | p ≤ z.1 ∧ q ≤ z.2}

structure Slots (T : Table U W) (μ : Measure ℝ) (a b : ι → ℝ) (F G : Flag U) where
  law : Finset ι → Measure Plane
  empty : law ∅ = Measure.dirac 0
  next : ∀ i s, i ∉ s → law (insert i s) = plus (atom μ (a i) (b i)) (law s)
  cuts : Measures T F G (law Finset.univ)

theorem Slots.measures (H : Slots T μ a b F G) : Measures T F G (joint μ a b) := by
  rw [← weights a b H.law H.empty H.next]
  exact H.cuts

theorem Slots.marginal (H : Slots T μ a b F G) (p : ℝ) :
    T.r (F p) = (row μ a : Measure ℝ).real (Ici p) := by
  rw [H.measures.left,← leftLaw (μ := μ) a b,map_measureReal_apply measurable_fst measurableSet_Ici]
  rfl

theorem Slots.opposite (H : Slots T μ a (-a) F G) (p q : ℝ) :
    T.r (T.meet (F p) (G q)) = (row μ a : Measure ℝ).real (Icc p (-q)) := by
  let P := Measure.pi (fun _ : ι => μ)
  rw [H.measures.both]
  change (P.map (fun x => (score a x,score (-a) x))).real _ =
    (P.map (score a)).real _
  have hm : MeasurableSet {z : Plane | p ≤ z.1 ∧ q ≤ z.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  rw [map_measureReal_apply ((scoreMeas a).prodMk (scoreMeas (-a))) hm,
    map_measureReal_apply (scoreMeas a) measurableSet_Icc]
  congr 1
  ext x
  simp [score,Finset.sum_neg_distrib]
  intro _
  constructor <;> intro h <;> linarith

abbrev Paired (T : Table U W) (μ : Measure ℝ) (i q : ℕ) (F G : Flag U) :=
  Slots T μ (fun k : Fin (q*(i+1)) => HarmonicCopy.padded (i+1) k)
    (fun k => HarmonicCopy.copy (i+1) q k) F G

theorem pairedRanks {i q : ℕ} (hq : 0 < q) (H : Paired T μ i q F G) (p : ℝ) :
    T.r (F p) = (row μ (weight i) : Measure ℝ).real (Ici p) ∧
    T.r (G p) = (ensemble μ i q).real (upper q p) ∧
    T.r (T.meet (F p) (G p)) =
      (coupling μ (i+1) q).real {z | p ≤ z.1 ∧ p ≤ z.2} := by
  rw [H.cuts.left,H.cuts.right,H.cuts.both,upperTail]
  exact chartCuts _ _ hq p H.law H.empty H.next

#print axioms Slots.opposite
#print axioms Slots.marginal
#print axioms pairedRanks
end
end Graviterra.Seed
