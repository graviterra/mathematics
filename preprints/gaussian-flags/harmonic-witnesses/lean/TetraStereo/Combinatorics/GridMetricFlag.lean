import TetraStereo.Combinatorics.GridMetricSum
import TetraStereo.Combinatorics.JointCuts
import TetraStereo.Combinatorics.RealCharts
import Mathlib.MeasureTheory.Function.L2Space

/-! # A squared distance on the actual closed cuts

A flag stores its decreasing cuts and the existence of a square-integrable
marginal. Its pairing with any other flag is constructed from the rational
rectangle theorem. The resulting cost can be computed on any realization
of those rectangles.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory Set Replication
open scoped Topology
noncomputable section

variable {L : Type*} [CompleteLattice L] {R : Rank L}

structure Geometry (R : Rank L) : Prop where
  strict : StrictMono R.r
  down : RankDirected.Descending R.r
  top : R.r ⊤ = 1
  bot : R.r ⊥ = 0

structure Flag (R : Rank L) where
  cut : ℝ → L
  anti : Antitone cut
  marginal : ∃ α : Measure ℝ, IsProbabilityMeasure α ∧ MemLp id 2 α ∧
    ∀ t, R.r (cut t) = α.real (Ici t)

theorem Flag.ext {A B : Flag R} (h : ∀ t, A.cut t = B.cut t) : A = B := by
  cases A; cases B; congr; exact funext h

def ofScore {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (R : Rank L) (X : ℝ → L) (hx : Antitone X)
    (x : Ω → ℝ) (mx : Measurable x) (ix : MemLp x 2 μ)
    (mass : ∀ t, R.r (X t) = μ.real {z | t ≤ x z}) : Flag R where
  cut := X
  anti := hx
  marginal := by
    refine ⟨μ.map x, Measure.isProbabilityMeasure_map mx.aemeasurable,
      (memLp_map_measure_iff measurable_id.aestronglyMeasurable mx.aemeasurable).mpr ix, ?_⟩
    intro t
    rw [map_measureReal_apply mx measurableSet_Ici]
    exact mass t

lemma closedCuts (G : Geometry R) (A : Flag R)
    {μ : Measure Plane} [IsProbabilityMeasure μ] {f : Plane → ℝ} (m : Measurable f)
    (h : ∀ t, R.r (A.cut t) = μ.real {z | t ≤ f z}) :
    extendQ (fun q : ℚ => A.cut q) = A.cut := by
  funext t
  have le : A.cut t ≤ extendQ (fun q : ℚ => A.cut q) t := by
    apply le_sInf
    rintro _ ⟨p,hp,rfl⟩
    exact A.anti hp.le
  by_contra e
  exact (G.strict (lt_of_le_of_ne le (Ne.symm e))).ne ((h t).trans
    (oneRank (R := R) G.strict G.down (A.anti.comp_monotone Rat.cast_mono) m
      (fun p => h p) t).symm)

def Joint (A B : Flag R) (μ : Measure Plane) : Prop :=
  ∀ p q, R.r (A.cut p ⊓ B.cut q) = μ.real {z | p ≤ z.1 ∧ q ≤ z.2}

/-- Independent of a choice of witnesses for the marginal laws. -/
theorem construct (G : Geometry R) (A B : Flag R) :
    ∃ μ : Measure Plane, IsProbabilityMeasure μ ∧ Joint A B μ ∧
      (∀ p, R.r (A.cut p) = μ.real {z | p ≤ z.1}) ∧
      (∀ q, R.r (B.cut q) = μ.real {z | q ≤ z.2}) ∧ MemLp Prod.fst 2 μ ∧ MemLp Prod.snd 2 μ := by
  obtain ⟨α,pa,ia,ma⟩ := A.marginal
  obtain ⟨β,pb,ib,mb⟩ := B.marginal
  have ax : Antitone (fun p : ℚ => A.cut p) := A.anti.comp_monotone Rat.cast_mono
  have ay : Antitone (fun q : ℚ => B.cut q) := B.anti.comp_monotone Rat.cast_mono
  obtain ⟨μ,m,f,g,r⟩ := CutLaw.joint (α := α) (β := β) R G.top ax ay
    (fun p => ma p) (fun q => mb q)
  have x (p : ℝ) : R.r (A.cut p) = μ.real {z | p ≤ z.1} := by
    rw [ma, ← f, map_measureReal_apply measurable_fst measurableSet_Ici]
    rfl
  have y (q : ℝ) : R.r (B.cut q) = μ.real {z | q ≤ z.2} := by
    rw [mb, ← g, map_measureReal_apply measurable_snd measurableSet_Ici]
    rfl
  have fa : MemLp (id : ℝ → ℝ) 2 (μ.map Prod.fst) := f.symm ▸ ia
  have fb : MemLp (id : ℝ → ℝ) 2 (μ.map Prod.snd) := g.symm ▸ ib
  refine ⟨μ,m,?_,x,y,fa.comp_of_map measurable_fst.aemeasurable,
    fb.comp_of_map measurable_snd.aemeasurable⟩
  intro p q
  have j := rectRank (R := R) (μ := μ) G.strict G.down ax ay measurable_fst measurable_snd
    (fun u v => (r u v).symm) p q
  rw [closedCuts G A measurable_fst x, closedCuts G B measurable_snd y] at j
  exact j


variable (G : Geometry R) (A B : Flag R)

def law := (construct G A B).choose
instance lawProb : IsProbabilityMeasure (law G A B) := (construct G A B).choose_spec.1
lemma joint : Joint A B (law G A B) := (construct G A B).choose_spec.2.1
lemma xmass : ∀ p, R.r (A.cut p) = (law G A B).real {z | p ≤ z.1} :=
  (construct G A B).choose_spec.2.2.1
lemma ymass : ∀ q, R.r (B.cut q) = (law G A B).real {z | q ≤ z.2} :=
  (construct G A B).choose_spec.2.2.2.1
lemma leftLp : MemLp Prod.fst 2 (law G A B) := (construct G A B).choose_spec.2.2.2.2.1
lemma rightLp : MemLp Prod.snd 2 (law G A B) := (construct G A B).choose_spec.2.2.2.2.2

def chart : Chart R (law G A B) :=
  ⟨A.cut, B.cut, A.anti, B.anti, xmass G A B, ymass G A B, joint G A B⟩

/-- The cost is the two-flag expectation, with no joint law input. -/
def sq := ∫ z, (z.1 - z.2)^2 ∂law G A B

lemma cost_nonneg : 0 ≤ sq G A B := integral_nonneg (fun _ => sq_nonneg _)

theorem law_unique {μ : Measure Plane} [IsProbabilityMeasure μ] (h : Joint A B μ) :
    law G A B = μ := by
  apply ext_tails
  intro p q
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact (joint G A B p q).symm.trans (h p q)

theorem law_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x y : Ω → ℝ} (mx : Measurable x) (my : Measurable y)
    (h : ∀ p q, R.r (A.cut p ⊓ B.cut q) = μ.real {z | p ≤ x z ∧ q ≤ y z}) :
    law G A B = μ.map (fun z => (x z,y z)) := by
  letI := Measure.isProbabilityMeasure_map (μ := μ) (mx.prodMk my).aemeasurable
  apply law_unique G A B
  intro p q
  rw [h,map_measureReal_apply (mx.prodMk my) (by measurability)]
  rfl

theorem sq_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x y : Ω → ℝ} (mx : Measurable x) (my : Measurable y)
    (h : ∀ p q, R.r (A.cut p ⊓ B.cut q) = μ.real {z | p ≤ x z ∧ q ≤ y z}) :
    sq G A B = ∫ z, (x z - y z)^2 ∂μ := by
  rw [sq,law_map G A B mx my h,integral_map (mx.prodMk my).aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun z : Plane => (z.1-z.2)^2) _)]


theorem sq_symm : sq G A B = sq G B A := by
  have h (p q : ℝ) :
      R.r (A.cut p ⊓ B.cut q) = (law G B A).real {z | p ≤ z.2 ∧ q ≤ z.1} := by
    rw [inf_comm, joint G B A]
    congr 1; ext; exact and_comm
  rw [sq_map G A B measurable_snd measurable_fst h, sq]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

theorem sq_same : sq G A A = 0 := by
  have h (p q : ℝ) :
      R.r (A.cut p ⊓ A.cut q) = (law G A A).real {z | p ≤ z.1 ∧ q ≤ z.1} := by
    rcases le_total p q with e|e
    · rw [inf_eq_right.mpr (A.anti e),xmass G A A]
      congr 1; ext z; exact ⟨fun h => ⟨e.trans h,h⟩,fun h => h.2⟩
    · rw [inf_eq_left.mpr (A.anti e),xmass G A A]
      congr 1; ext z; exact ⟨fun h => ⟨h,e.trans h⟩,fun h => h.1⟩
  rw [sq_map G A A measurable_fst measurable_fst h]
  simp

theorem sq_sep : sq G A B = 0 ↔ A = B := by
  refine ⟨fun h => ?_, fun e => e ▸ sq_same G _⟩
  have int : Integrable (fun z => (z.1-z.2)^2) (law G A B) :=
    ((leftLp G A B).sub (rightLp G A B)).integrable_sq
  have ae := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) int).mp h
  have eq : ∀ᵐ z ∂law G A B, z.1 = z.2 := by
    filter_upwards [ae] with z hz
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  apply Flag.ext
  intro t
  have x : R.r (A.cut t ⊓ B.cut t) = R.r (A.cut t) := by
    rw [joint G A B, xmass G A B]
    apply measureReal_congr
    filter_upwards [eq] with z hz
    change (t ≤ z.1 ∧ t ≤ z.2) = (t ≤ z.1)
    simp [hz]
  have y : R.r (A.cut t ⊓ B.cut t) = R.r (B.cut t) := by
    rw [joint G A B, ymass G A B]
    apply measureReal_congr
    filter_upwards [eq] with z hz
    change (t ≤ z.1 ∧ t ≤ z.2) = (t ≤ z.2)
    simp [hz]
  have le {U V : L} (e : R.r U = R.r V) (l : U ≤ V) : U = V := by
    by_contra ne
    exact (G.strict (lt_of_le_of_ne l ne)).ne e
  exact (le x inf_le_left).symm.trans (le y inf_le_right)

def plus : Flag R :=
  ofScore R (sumCut A.cut B.cut) (sumCut_anti _ _) (fun z : Plane => z.1 + z.2)
    (measurable_fst.add measurable_snd) ((leftLp G A B).add (rightLp G A B))
    (sumRank G.strict G.down A.anti B.anti measurable_fst measurable_snd
      (xmass G A B) (joint G A B))

def half : Flag R :=
  ofScore R (fun t => sumCut A.cut B.cut (2*t))
    (fun _ _ e => sumCut_anti _ _ (mul_le_mul_of_nonneg_left e (by norm_num)))
    (fun z : Plane => 2⁻¹ * (z.1 + z.2)) (by fun_prop)
    (((leftLp G A B).add (rightLp G A B)).const_mul (2:ℝ)⁻¹)
    (fun t => by
      rw [sumRank G.strict G.down A.anti B.anti measurable_fst measurable_snd
        (xmass G A B) (joint G A B)]
      congr 1; ext; exact (le_inv_mul_iff₀ (by norm_num : (0:ℝ)<2)).symm)

theorem half_left : 4 * sq G (half G A B) A = sq G A B := by
  have h (p q : ℝ) : R.r ((half G A B).cut p ⊓ A.cut q) =
      (law G A B).real {z | p ≤ 2⁻¹*(z.1+z.2) ∧ q ≤ z.1} := by
    change R.r (sumCut A.cut B.cut (2*p) ⊓ _) = _
    rw [sumRankLeft G.strict G.down A.anti B.anti measurable_fst measurable_snd
      (ymass G A B) (joint G A B)]
    simp only [le_inv_mul_iff₀ (by norm_num : (0:ℝ)<2)]
  rw [sq_map G _ _ (by fun_prop) measurable_fst h, ← integral_const_mul, sq]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

theorem half_right : 4 * sq G (half G A B) B = sq G A B := by
  have h : half G A B = half G B A := Flag.ext fun _ => sumComm _ _ _
  rw [h,half_left,sq_symm G B A]

#print axioms construct
#print axioms sq_sep
#print axioms half_left
#print axioms half_right

end
end Graviterra.GridMetric
