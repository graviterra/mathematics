import TetraStereo.Combinatorics.SevenMidpoint
import Mathlib.MeasureTheory.Measure.Content
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Prod

namespace Graviterra.Midpoint.TailPair
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
variable {L : Type} [Lattice L] {R : L → ℝ} {P X : ℝ → L}

/-- One finitely additive probability on the plane realizes all the
thresholds. Only its values on compact sets will enter the measure. -/
theorem charge (h : TailPair R P X) :
    ∃ m, Charge m ∧ (∀ s, m (east s) = R (P s)) ∧
      (∀ t, m (north t) = R (X t)) ∧
      (∀ s t, m (east s ∩ north t) = R (P s ⊓ X t)) := by
  classical
  choose g c hc using fun S => h.grid S
  let F := Ultrafilter.of (atTop : Filter (Finset ℝ))
  have lim (A : Set Plane) :
      ∃ r : ℝ, Tendsto (fun S => g S A) F (𝓝 r) := by
    let f := fun S => g S A
    have hb : Icc (0:ℝ) 1 ∈ Ultrafilter.map f F := by
      apply Ultrafilter.mem_map.mpr
      apply Filter.Eventually.of_forall
      intro S
      exact ⟨(c S).positive A, ((c S).mono (subset_univ A)).trans_eq (c S).full⟩
    obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hb
    exact ⟨x,hx⟩
  choose m hm using lim
  have hf : (F : Filter (Finset ℝ)) ≤ atTop := Ultrafilter.of_le _
  have mem (s : ℝ) : ∀ᶠ S in (F : Filter (Finset ℝ)), s ∈ S := by
    filter_upwards [hf (eventually_ge_atTop ({s} : Finset ℝ))] with S hs
    exact hs (Finset.mem_singleton_self s)
  refine ⟨m,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact fun A => ge_of_tendsto' (hm A) (fun S => (c S).positive A)
  · exact tendsto_nhds_unique (hm _) (tendsto_const_nhds.congr fun S => (c S).full.symm)
  · exact fun {A B} hab => le_of_tendsto_of_tendsto' (hm A) (hm B) (fun S => (c S).mono hab)
  · exact fun A B => le_of_tendsto_of_tendsto' (hm _) ((hm A).add (hm B)) (fun S => (c S).union A B)
  · exact fun {A B} hd => tendsto_nhds_unique (hm _)
      (((hm A).add (hm B)).congr fun S => ((c S).add hd).symm)
  · intro s
    apply tendsto_nhds_unique (hm _)
    exact tendsto_const_nhds.congr' ((mem s).mono fun S hs => ((hc S).1 s hs).symm)
  · intro t
    apply tendsto_nhds_unique (hm _)
    exact tendsto_const_nhds.congr' ((mem t).mono fun S ht => ((hc S).2.1 t ht).symm)
  · intro s t
    apply tendsto_nhds_unique (hm _)
    apply tendsto_const_nhds.congr'
    filter_upwards [mem s,mem t] with S hs ht
    exact ((hc S).2.2 s hs t ht).symm

namespace Charge
variable {m : Set Plane → ℝ} (c : Charge m)
def content : Content Plane where
  toFun K := ⟨m K,c.positive K⟩
  mono' _ _ h := c.mono h
  sup_disjoint' _ _ h _ _ := NNReal.eq (c.add h)
  sup_le' A B := c.union A B

theorem open_le (A : Set Plane) (ha : IsOpen A) :
    c.content.measure A ≤ ENNReal.ofReal (m A) := by
  rw [Content.measure_apply _ ha.measurableSet,Content.outerMeasure_of_isOpen _ A ha]
  refine iSup_le fun K => iSup_le fun hk => ?_
  exact (ENNReal.ofReal_eq_coe_nnreal (c.positive K)).ge.trans (ENNReal.ofReal_le_ofReal (c.mono hk))

end Charge
end
end Graviterra.Midpoint.TailPair

namespace Graviterra.Midpoint.TailPair
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
variable {L : Type} [Lattice L] {R : L → ℝ} {P X : ℝ → L}

def Exhausts (f : ℝ → ℝ) : Prop :=
  Tendsto f atTop (𝓝 0) ∧ Tendsto (fun K => f (-K)) atTop (𝓝 1)
def LeftRank (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, Tendsto (fun d : ℝ => f (t-d)) (𝓝[>] 0) (𝓝 (f t))

namespace Charge
variable {m : Set Plane → ℝ} (c : Charge m)

theorem finite : IsFiniteMeasure c.content.measure :=
  ⟨lt_of_le_of_lt (c.open_le univ isOpen_univ) ENNReal.ofReal_lt_top⟩

theorem open_bound (A : Set Plane) (ha : IsOpen A) :
    c.content.measure.real A ≤ m A := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (c.open_le A ha)
  rwa [ENNReal.toReal_ofReal (c.positive A)] at h

theorem compact_bound (A : Set Plane) (ha : IsCompact A) :
    m A ≤ c.content.measure.real A := by
  letI := c.finite
  let K : Compacts Plane := ⟨A,ha⟩
  have e : ENNReal.ofReal (m A) ≤ c.content.measure A := by
    rw [Content.measure_apply _ ha.isClosed.measurableSet, ENNReal.ofReal_eq_coe_nnreal (c.positive A)]
    exact c.content.le_outerMeasure_compacts K
  have h := ENNReal.toReal_mono (measure_ne_top _ _) e
  rwa [ENNReal.toReal_ofReal (c.positive A)] at h

theorem probability (h : TailPair R P X)
    (p : ∀ s, m (east s) = R (P s)) (x : ∀ t, m (north t) = R (X t))
    (px : ∀ s t, m (east s ∩ north t) = R (P s ⊓ X t))
    (ep : Exhausts (R ∘ P)) (ex : Exhausts (R ∘ X)) :
    IsProbabilityMeasure c.content.measure := by
  letI := c.finite
  have hu : c.content.measure.real univ = 1 := by
    refine le_antisymm ((c.open_bound _ isOpen_univ).trans_eq c.full) ?_
    have l := (((ep.2.add ex.2).sub (tendsto_const_nhds (x:=(1:ℝ)))).sub ep.1).sub ex.1
    norm_num only [sub_zero, add_sub_cancel_right] at l
    apply le_of_tendsto' l
    intro a
    let A : Set Plane := Icc ((-a,-a) : Plane) (a,a)
    have hsub : east (-a) ∩ north (-a) ⊆ A ∪ (east a ∪ north a) := by
      intro z hz
      by_cases h₁ : a ≤ z.1
      · exact Or.inr (Or.inl h₁)
      by_cases h₂ : a ≤ z.2
      · exact Or.inr (Or.inr h₂)
      exact Or.inl ⟨⟨hz.1,hz.2⟩,⟨le_of_not_ge h₁,le_of_not_ge h₂⟩⟩
    have hh := (c.mono hsub).trans (c.union _ _)
    have ht := c.union (east a) (north a)
    rw [px] at hh
    rw [p,x] at ht
    have hk := (c.compact_bound A isCompact_Icc).trans (measureReal_mono (subset_univ A))
    simp only [Function.comp_apply]
    linarith only [hh,ht,hk,h.both (-a) (-a)]
  constructor
  rw [← ofReal_measureReal,hu,ENNReal.ofReal_one]

theorem closed_bound [IsProbabilityMeasure c.content.measure] (A : Set Plane) (ha : IsClosed A) :
    m A ≤ c.content.measure.real A := by
  have h := c.open_bound _ ha.isOpen_compl
  rw [probReal_compl_eq_one_sub ha.measurableSet] at h
  have g := c.add (disjoint_compl_right (a:=A))
  rw [union_compl_self,c.full] at g
  linarith

end Charge
end
end Graviterra.Midpoint.TailPair

namespace Graviterra.Midpoint
open MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- The two weighted tail integrals for a closed upper-tail function. -/
def Tails (f : ℝ → ℝ) : Prop :=
  (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a * f a)) < ⊤ ∧
  (∫⁻ a in Iio (0 : ℝ), ENNReal.ofReal (|a| * (1 - f a))) < ⊤

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem tail_swap (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set ℝ) (hs : MeasurableSet S) (A : ℝ → Ω → Prop)
    (ha : MeasurableSet {v : ℝ × Ω | A v.1 v.2})
    (g : ℝ → ℝ) (hg : Measurable g) (hn : ∀ t ∈ S, 0 ≤ g t) :
    (∫⁻ t in S, ENNReal.ofReal (g t * μ.real {u | A t u})) =
      ∫⁻ u, ∫⁻ t in {t | A t u} ∩ S, ENNReal.ofReal (g t) ∂volume ∂μ := by
  let K := fun t u => {v | A t v}.indicator (fun _ => ENNReal.ofReal (g t)) u
  have hK : Measurable (Function.uncurry K) := by
    have he : Function.uncurry K = {v : ℝ × Ω | A v.1 v.2}.indicator
        (fun v => ENNReal.ofReal (g v.1)) := by
      funext v
      by_cases h : A v.1 v.2 <;> simp [Function.uncurry, K, h]
    rw [he]
    exact (hg.comp measurable_fst).ennreal_ofReal.indicator ha
  calc
    _ = ∫⁻ t in S, ∫⁻ u, K t u ∂μ := by
      refine setLIntegral_congr_fun hs fun t ht => ?_
      have h : MeasurableSet {u | A t u} :=
        ha.preimage (measurable_const.prodMk measurable_id)
      rw [ENNReal.ofReal_mul (hn t ht), ofReal_measureReal]
      exact (lintegral_indicator_const h _).symm
    _ = ∫⁻ u, ∫⁻ t in S, K t u ∂volume ∂μ := lintegral_lintegral_swap hK.aemeasurable
    _ = _ := by
      refine lintegral_congr fun u => ?_
      have h : MeasurableSet {t | A t u} :=
        ha.preimage (measurable_id.prodMk measurable_const)
      rw [← setLIntegral_indicator h]
      refine lintegral_congr fun t => ?_
      by_cases htt : A t u <;> simp [K, htt]

private theorem tail_upper (x : ℝ) :
    (∫⁻ t in {t | t ≤ x} ∩ Ioi (0 : ℝ), ENNReal.ofReal t) =
      ENNReal.ofReal ((max x 0)^2 / 2) := by
  rw [show {t | t ≤ x} ∩ Ioi (0 : ℝ) = Ioc 0 x by ext; simp [and_comm]]
  rcases le_total 0 x with hx | hx
  · have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 x)] (fun t : ℝ => t) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht using ht.1.le
    have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 x :=
      continuous_id.intervalIntegrable _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn, ← intervalIntegral.integral_of_le hx,
      integral_id, max_eq_left hx]
    simp
  · simp [Ioc_eq_empty_of_le hx, max_eq_right hx]

private theorem tail_lower (x : ℝ) :
    (∫⁻ t in {t | x < t} ∩ Iio (0 : ℝ), ENNReal.ofReal |t|) =
      ENNReal.ofReal ((min x 0)^2 / 2) := by
  rw [show {t | x < t} ∩ Iio (0 : ℝ) = Ioo x 0 by rfl, restrict_Ioo_eq_restrict_Ioc]
  rcases le_total x 0 with hx | hx
  · have hn : 0 ≤ᵐ[volume.restrict (Ioc x 0)] (fun t : ℝ => |t|) :=
      Filter.Eventually.of_forall fun t => abs_nonneg t
    have hi : IntervalIntegrable (fun t : ℝ => |t|) volume x 0 :=
      continuous_id.abs.intervalIntegrable _ _
    have he : (∫ t in x..0, |t|) = ∫ t in x..0, -t := by
      refine intervalIntegral.integral_congr fun t ht => abs_of_nonpos ?_
      rw [uIcc_of_le hx] at ht
      exact ht.2
    rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn, ← intervalIntegral.integral_of_le hx,
      he, intervalIntegral.integral_neg, integral_id, min_eq_left hx]
    simp [neg_div]
  · simp [Ioc_eq_empty_of_le hx, min_eq_right hx]

/-- The sum of the two weighted tails is half the second moment, including
when either side is infinite. Complementing the closed upper tail gives the
strict inequality in the lower tail. -/
theorem tails_sum {p : Ω → ℝ} {f : ℝ → ℝ} (hp : Measurable p)
    (ht : ∀ t, μ.real {u | t ≤ p u} = f t) :
    (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal (a * f a)) +
    (∫⁻ a in Iio (0 : ℝ), ENNReal.ofReal (|a| * (1 - f a))) =
      ∫⁻ u, ENNReal.ofReal (p u ^ 2 / 2) ∂μ := by
  have hu := tail_swap μ (Ioi 0) measurableSet_Ioi (fun t u => t ≤ p u)
    (measurableSet_le measurable_fst (hp.comp measurable_snd))
    id measurable_id (fun _ h => le_of_lt h)
  have hl := tail_swap μ (Iio 0) measurableSet_Iio (fun t u => p u < t)
    (measurableSet_lt (hp.comp measurable_snd) measurable_fst)
    (fun t => |t|) continuous_id.abs.measurable (fun t _ => abs_nonneg t)
  have hc (t : ℝ) : μ.real {u | p u < t} = 1 - f t := by
    rw [show {u | p u < t} = {u | t ≤ p u}ᶜ by ext; simp,
      probReal_compl_eq_one_sub (measurableSet_le measurable_const hp), ht]
  simp only [id_eq, ht, tail_upper] at hu
  simp only [hc, tail_lower] at hl
  have hm : Measurable (fun u => ENNReal.ofReal ((max (p u) 0)^2 / 2)) := by fun_prop
  rw [hu, hl, ← lintegral_add_left hm]
  refine lintegral_congr fun u => ?_
  rcases le_total (p u) 0 with h | h
  · simp [max_eq_right h, min_eq_left h]
  · simp [max_eq_left h, min_eq_right h]

theorem tails_iff {p : Ω → ℝ} {f : ℝ → ℝ} (hp : Measurable p)
    (ht : ∀ t, μ.real {u | t ≤ p u} = f t) :
    Tails f ↔ Integrable (fun u => p u ^ 2) μ := by
  have hm : Measurable (fun u => p u ^ 2 / 2) := by fun_prop
  have hn : 0 ≤ᵐ[μ] (fun u => p u ^ 2 / 2) :=
    Filter.Eventually.of_forall fun _ => div_nonneg (sq_nonneg _) zero_le_two
  rw [Tails, ← ENNReal.add_lt_top, tails_sum hp ht, lt_top_iff_ne_top,
    lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable hn]
  constructor
  · intro h
    simpa only [div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h.mul_const 2
  · exact fun h => h.div_const _

end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {L : Type} [Lattice L]

/-- Ordered tail loss integrated over all positive threshold displacements. -/
def defect (R : L → ℝ) (P X : ℝ → L) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0 : ℝ), ∫⁻ a : ℝ,
    ENNReal.ofReal (R (P a) - R (P a ⊓ X (a - r)))

def defectSq (R : L → ℝ) (P X : ℝ → L) : ℝ :=
  (2 * (defect R P X + defect R X P)).toReal

namespace Law
variable {R : L → ℝ} {P X : ℝ → L}

private theorem triangle_area (d : ℝ) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (d - r)) = ENNReal.ofReal ((max d 0)^2 / 2) := by
  have he : (Ioi (0 : ℝ)).indicator (fun r => ENNReal.ofReal (d - r)) =
      (Ioc 0 d).indicator (fun r => ENNReal.ofReal (d - r)) := by
    funext r
    by_cases hr : 0 < r
    · by_cases hd : r ≤ d
      · simp [Set.indicator, hr, hd]
      · simp [Set.indicator, hr, hd, ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_ge hd))]
    · simp [Set.indicator, hr]
  rw [← lintegral_indicator measurableSet_Ioi, he, lintegral_indicator measurableSet_Ioc]
  rcases le_total d 0 with hd | hd
  · simp [Ioc_eq_empty_of_le hd, max_eq_right hd]
  rw [max_eq_left hd]
  have hi : IntervalIntegrable (fun r : ℝ => d - r) volume 0 d :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 d)] (fun r : ℝ => d - r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact sub_nonneg.mpr hr.2
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 hn, ← intervalIntegral.integral_of_le hd]
  have hsym : (∫ r in (0 : ℝ)..d, d - r) = ∫ r in (0 : ℝ)..d, r := by
    simpa only [sub_self, sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := d) (fun r : ℝ => r) d
  have hs : (∫ r in (0 : ℝ)..d, d - r) = d * d - ∫ r in (0 : ℝ)..d, r := by
    rw [intervalIntegral.integral_sub (g := fun r : ℝ => r) intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact congrArg ENNReal.ofReal (by linarith)

variable (l : Law R P X)

private def strip (r a : ℝ) (u : l.Ω) : ℝ≥0∞ :=
  if l.x u + r < a ∧ a ≤ l.p u then 1 else 0

private theorem defect_event (r a : ℝ) :
    ENNReal.ofReal (R (P a) - R (P a ⊓ X (a - r))) = ∫⁻ u, l.strip r a u ∂l.μ := by
  have hm : MeasurableSet {u | a ≤ l.p u ∧ a - r ≤ l.x u} :=
    (measurableSet_le measurable_const l.hp).inter (measurableSet_le measurable_const l.hx)
  have hs : {u | a ≤ l.p u ∧ a - r ≤ l.x u} ⊆ {u | a ≤ l.p u} := fun _ hu => hu.1
  rw [← l.tailP, ← l.tailPX, ← measureReal_diff hs hm, ofReal_measureReal,
    ← lintegral_indicator_one ((measurableSet_le measurable_const l.hp).diff hm)]
  apply lintegral_congr
  intro u
  by_cases h : a ≤ l.p u
  · simp [strip, Set.indicator, h]
  · simp [strip, Set.indicator, h]

/-- At fixed displacement r the admissible cuts form the half-open interval
(x + r, p]. Its volume is the positive part of p - x - r. -/
private theorem defect_slice (r : ℝ) :
    (∫⁻ a : ℝ, ENNReal.ofReal (R (P a) - R (P a ⊓ X (a - r)))) =
      ∫⁻ u, ENNReal.ofReal (l.p u - l.x u - r) ∂l.μ := by
  have hs : MeasurableSet {z : ℝ × l.Ω | l.x z.2 + r < z.1 ∧ z.1 ≤ l.p z.2} :=
    (measurableSet_lt ((l.hx.comp measurable_snd).add measurable_const) measurable_fst).inter
      (measurableSet_le measurable_fst (l.hp.comp measurable_snd))
  have hm : Measurable (Function.uncurry (l.strip r)) :=
    Measurable.ite hs measurable_const measurable_const
  simp_rw [l.defect_event]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun u => ?_
  rw [sub_sub, ← Real.volume_Ioc, ← lintegral_indicator_one measurableSet_Ioc]
  exact lintegral_congr fun a => by simp [strip, Set.indicator]

/-- Tonelli's theorem first removes the threshold variable, then the
displacement. No measurability of the lattice-valued representatives is needed. -/
theorem defect_eq :
    defect R P X = ∫⁻ u, ENNReal.ofReal ((max (l.p u - l.x u) 0)^2 / 2) ∂l.μ := by
  have hm : Measurable (Function.uncurry
      (fun (r : ℝ) (u : l.Ω) => ENNReal.ofReal (l.p u - l.x u - r))) :=
    (((l.hp.sub l.hx).comp measurable_snd).sub measurable_fst).ennreal_ofReal
  unfold defect
  simp_rw [l.defect_slice]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  exact lintegral_congr fun u => triangle_area (l.p u - l.x u)

private theorem pospart_identity (p x : ℝ) :
    2 * (ENNReal.ofReal ((max (p - x) 0)^2 / 2) + ENNReal.ofReal ((max (x - p) 0)^2 / 2)) =
      ENNReal.ofReal ((p - x)^2) := by
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  rcases le_total p x with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring

theorem integrable_sq_diff : Integrable (fun u => (l.p u - l.x u)^2) l.μ := by
  have he (u : l.Ω) : (l.p u - l.x u)^2 = l.p u ^ 2 + l.x u ^ 2 - 2 * (l.p u * l.x u) := by
    ring
  simp_rw [he]
  exact (l.hp2.add'' l.hx2).sub' (l.integrable_prod.const_mul 2)

/-- This identity in the extended nonnegative reals excludes infinite defects
before applying `toReal`. -/
theorem defect_sum :
    2 * (defect R P X + defect R X P) = ENNReal.ofReal l.dsq := by
  have hm : Measurable (fun u => ENNReal.ofReal ((max (l.p u - l.x u) 0)^2 / 2)) :=
    ((((l.hp.sub l.hx).max measurable_const).pow_const 2).div_const 2).ennreal_ofReal
  have hf : defect R X P = ∫⁻ u, ENNReal.ofReal ((max (l.x u - l.p u) 0)^2 / 2) ∂l.μ :=
    l.flip.defect_eq
  rw [l.defect_eq, hf, ← lintegral_add_left hm, ← lintegral_const_mul' _ _ (by simp), dsq,
    ofReal_integral_eq_lintegral_ofReal l.integrable_sq_diff (ae_of_all _ fun _ => sq_nonneg _)]
  exact lintegral_congr fun u => pospart_identity (l.p u) (l.x u)

include l in
theorem defect_finite : defect R P X < ∞ := by
  have h := l.defect_sum
  by_contra! ht
  rw [top_le_iff.mp ht] at h
  simp at h

include l in
theorem defect_metric : defectSq R P X = distSq R P X := by
  rw [defectSq, l.defect_sum, l.metric, ENNReal.toReal_ofReal]
  exact integral_nonneg fun _ => sq_nonneg _

end Law
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint.TailPair
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped ENNReal NNReal
noncomputable section
variable {L : Type} [Lattice L] {R : L → ℝ} {P X : ℝ → L}

private theorem closed_eq {m : Set Plane → ℝ} (c : Charge m)
    [IsProbabilityMeasure c.content.measure] (A : Set Plane) (ha : IsClosed A)
    (B : ℝ → Set Plane) {f : ℝ → ℝ}
    (hs : ∀ d, 0 < d → A ⊆ interior (B d))
    (hb : ∀ d, 0 < d → m (B d) ≤ f d)
    (h : Tendsto f (𝓝[>] 0) (𝓝 (m A))) : c.content.measure.real A = m A := by
  refine le_antisymm (ge_of_tendsto h ?_) (c.closed_bound _ ha)
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (measureReal_mono (hs d hd)).trans ((c.open_bound _ isOpen_interior).trans
    ((c.mono interior_subset).trans (hb d hd)))

/-- The two tails prevent mass from escaping. Continuity from the left
determines the probabilities of closed rectangles, including atoms. -/
theorem plane_law (h : TailPair R P X)
    (ep : Exhausts (R ∘ P)) (ex : Exhausts (R ∘ X))
    (lp : LeftRank (R ∘ P)) (lx : LeftRank (R ∘ X)) :
    ∃ μ : Measure Plane, IsProbabilityMeasure μ ∧
      (∀ s, μ.real (east s) = R (P s)) ∧ (∀ t, μ.real (north t) = R (X t)) ∧
      (∀ s t, μ.real (east s ∩ north t) = R (P s ⊓ X t)) := by
  obtain ⟨m,c,p,x,px⟩ := h.charge
  letI : IsProbabilityMeasure c.content.measure := c.probability h p x px ep ex
  have ce (s : ℝ) : IsClosed (east s) := isClosed_le continuous_const continuous_fst
  have cn (s : ℝ) : IsClosed (north s) := isClosed_le continuous_const continuous_snd
  have e (s d : ℝ) (hd : 0 < d) : east s ⊆ interior (east (s-d)) :=
    subset_trans (show east s ⊆ {z : Plane | s-d < z.1} from
      fun _ hz => lt_of_lt_of_le (sub_lt_self _ hd) hz)
      (interior_maximal (fun z hz => show s-d ≤ z.1 from le_of_lt (show s-d < z.1 from hz)) (isOpen_lt continuous_const continuous_fst))
  have n (s d : ℝ) (hd : 0 < d) : north s ⊆ interior (north (s-d)) :=
    subset_trans (show north s ⊆ {z : Plane | s-d < z.2} from
      fun _ hz => lt_of_lt_of_le (sub_lt_self _ hd) hz)
      (interior_maximal (fun z hz => show s-d ≤ z.2 from le_of_lt (show s-d < z.2 from hz)) (isOpen_lt continuous_const continuous_snd))
  refine ⟨c.content.measure,inferInstance,?_,?_,?_⟩
  · intro s
    rw [← p]
    exact closed_eq c _ (ce s) _ (e s) (fun d _ => (p (s-d)).le) (by rw [p]; exact lp s)
  · intro t
    rw [← x]
    exact closed_eq c _ (cn t) _ (n t) (fun d _ => (x (t-d)).le) (by rw [x]; exact lx t)
  · intro s t
    have lim := (((lp s).sub (tendsto_const_nhds (x:=(R ∘ P) s))).add
      ((lx t).sub (tendsto_const_nhds (x:=(R ∘ X) t)))).add
        (tendsto_const_nhds (x:= R (P s ⊓ X t)))
    rw [sub_self,sub_self,zero_add,zero_add,← px] at lim
    rw [← px]
    refine closed_eq c _ ((ce s).inter (cn t)) (fun d => east (s-d) ∩ north (t-d)) ?_ ?_ lim
    · intro d hd
      rw [interior_inter]
      exact inter_subset_inter (e s d hd) (n t d hd)
    · intro d hd
      simp only [Function.comp_apply,px]
      linarith only [(h.dx (s-d) s (t-d) (sub_le_self s hd.le)).2,
        (h.dy s (t-d) t (sub_le_self t hd.le)).2]

#print axioms plane_law
end
end Graviterra.Midpoint.TailPair

namespace Graviterra.Midpoint
open Exterior SevenModel SmallImage SmallImage.RankMetric Filter Topology Finset
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

open MeasureTheory TailPair
open scoped ENNReal

/-- Unit-mass flags with closed upper cuts and both weighted tail integrals finite. -/
structure Filtration (X : Family3) : Prop where
  nested : Nested F hF X
  left : ClosedCuts F hF X
  ends : Exhausts (Rk F hF ∘ X)
  tails : Tails (Rk F hF ∘ X)

variable {F hF} {X Y : Family3}

theorem Filtration.joint (hx : Filtration F hF X) (hy : Filtration F hF Y) :
    Nonempty (Law (Rk F hF) X Y) := by
  have h := nested_pair hx.nested hy.nested
  obtain ⟨μ,hμ,p,x,px⟩ := h.plane_law hx.ends hy.ends hx.left hy.left
  letI := hμ
  have p' : ∀ s, μ.real {z | s ≤ z.1} = (Rk F hF ∘ X) s := p
  have x' : ∀ t, μ.real {z | t ≤ z.2} = (Rk F hF ∘ Y) t := x
  exact ⟨{ antiP := h.antiP, antiX := h.antiX, Ω := Plane, μ := μ,
           p := Prod.fst, x := Prod.snd, hp := measurable_fst, hx := measurable_snd,
           hp2 := (tails_iff measurable_fst p').mp hx.tails,
           hx2 := (tails_iff measurable_snd x').mp hy.tails,
           tailP := p, tailX := x, tailPX := px }⟩

theorem Filtration.admissible (hx : Filtration F hF X) : Admissible F hF X := by
  obtain ⟨l⟩ := hx.joint hx
  exact ⟨hx.nested,l.sqInt,hx.left⟩

theorem Filtration.distance (hx : Filtration F hF X) (hy : Filtration F hF Y) :
    defectSq (Rk F hF) X Y = distSq (Rk F hF) X Y := by
  obtain ⟨l⟩ := hx.joint hy
  exact l.defect_metric

theorem Filtration.finite (hx : Filtration F hF X) (hy : Filtration F hF Y) :
    defect (Rk F hF) X Y < ∞ := by
  obtain ⟨l⟩ := hx.joint hy
  exact l.defect_finite

variable (F hF)

/-- The metric predicate is stated using only the two iterated
nonnegative integrals. It makes no reference to a probability space. -/
def MetricMidpoint (X Y A : Family3) : Prop :=
  ∀ P : Family3, Filtration F hF P →
    defectSq (Rk F hF) P A ≤
      (defectSq (Rk F hF) P X + defectSq (Rk F hF) P Y)/2 - defectSq (Rk F hF) X Y/4

theorem metric_unique {A B : Family3} (hx : Filtration F hF X) (hy : Filtration F hF Y)
    (ha : Filtration F hF A) (hb : Filtration F hF B)
    (a : MetricMidpoint F hF X Y A) (b : MetricMidpoint F hF X Y B) : Same F hF A B := by
  apply (zero_iff F hF ha.admissible hb.admissible).mp
  refine le_antisymm ?_ ((nested_pair ha.nested hb.nested).distSq_nonneg
    (nested_pair hb.nested ha.nested) ha.admissible.finite hb.admissible.finite)
  have e (Z : Family3) : distSq (Rk F hF) Z Z = 0 := by unfold distSq; ring
  have ax := a X hx
  have ay := a Y hy
  have ba := b A ha
  rw [hx.distance ha,hx.distance hx,hx.distance hy,e] at ax
  rw [hy.distance ha,hy.distance hy,hy.distance hx,hx.distance hy,e,
    dist_comm F hF hy.admissible hx.admissible] at ay
  rw [ha.distance hb,ha.distance hx,ha.distance hy,hx.distance hy,
    dist_comm F hF ha.admissible hx.admissible,dist_comm F hF ha.admissible hy.admissible] at ba
  linarith only [ax,ay,ba]

#print axioms Filtration.joint
#print axioms Filtration.distance
#print axioms Filtration.finite
#print axioms metric_unique
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section
variable {L : Type} [Lattice L] {R : L → ℝ} {P : ℝ → L}

/-- Clip outside all cuts used by this grid. The clipped variable has a
second moment, and its grid values and grid tail probabilities are unchanged. -/
private theorem clipped_diagonal {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : Ω → ℝ}
    (antiP : ∀ s t, s ≤ t → R (P s ⊓ P t) = R (P t)) (hp : Measurable p)
    (tailP : ∀ s, μ.real {u | s ≤ p u} = R (P s)) (n : ℕ) :
    cross R P P n n = ∫ u, Q n (p u) ^ 2 ∂μ := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun i => |qCut n i|).bddAbove
  let d := |c| + 1
  let x := fun u => max (-d) (min d (p u))
  have hx : Measurable x := by unfold x; fun_prop
  have hx2 : Integrable (fun u => x u ^ 2) μ := by
    have hm : Measurable (fun u => x u ^ 2) := by fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable (d ^ 2) (ae_of_all _ fun u => ?_)
    have hd : 0 ≤ d := add_nonneg (abs_nonneg _) zero_le_one
    have he : |x u| ≤ d :=
      abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (x u)]
    exact pow_le_pow_left₀ (abs_nonneg _) he _
  have hcut (i : Fin (2*n*n)) (u : Ω) : qCut n i ≤ x u ↔ qCut n i ≤ p u := by
    have hb : |qCut n i| ≤ c := hc (Set.mem_range_self i)
    have ha : -d < qCut n i := by
      unfold d
      linarith only [hb, neg_le_abs (qCut n i), le_abs_self c]
    have hd : qCut n i ≤ d := by
      unfold d
      linarith only [hb, le_abs_self (qCut n i), le_abs_self c]
    simp [x, ha.not_ge, hd]
  let B : ℝ → Set Ω := fun s => {u | s ≤ x u}
  have hB (s t : ℝ) (h : s ≤ t) : μ.real (B s ⊓ B t) = μ.real (B t) := by
    rw [inf_eq_right.mpr (show B t ≤ B s from fun _ hu => h.trans hu)]
  let l := Law.ofMarginal hB hx hx2 (fun _ => rfl)
  have hm (i : Fin (2*n*n)) : μ.real (B (qCut n i)) = R (P (qCut n i)) := by
    simp only [B, hcut, tailP]
  have hj (i j : Fin (2*n*n)) :
      μ.real (B (qCut n i) ⊓ B (qCut n j)) = R (P (qCut n i) ⊓ P (qCut n j)) := by
    rcases le_total (qCut n i) (qCut n j) with h | h
    · rw [hB _ _ h, hm, antiP _ _ h]
    · rw [inf_comm, inf_comm (P _), hB _ _ h, hm, antiP _ _ h]
  have hQ (u : Ω) : Q n (x u) = Q n (p u) := by simp only [Q, hcut]
  have he : cross μ.real B B n n = ∫ u, Q n (x u) * Q n (x u) ∂μ := l.cross_eq _ _
  simpa only [cross, marg, row, hm, hj, hQ, sq] using he

private theorem fatou_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : ℕ → Ω → ℝ≥0∞) (g : Ω → ℝ≥0∞) (r : ℝ≥0∞)
    (hg : ∀ n, Measurable (G n))
    (hl : ∀ u, Tendsto (fun n => G n u) atTop (𝓝 (g u)))
    (hi : Tendsto (fun n => ∫⁻ u, G n u ∂μ) atTop (𝓝 r)) :
    (∫⁻ u, g u ∂μ) ≤ r := by
  calc
    _ = ∫⁻ u, liminf (fun n => G n u) atTop ∂μ :=
      lintegral_congr fun u => (hl u).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ u, G n u ∂μ) atTop := lintegral_liminf_le hg
    _ = r := hi.liminf_eq

private theorem integral_Q_sq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : Ω → ℝ} (hp : Measurable p) (n : ℕ) :
    ENNReal.ofReal (∫ u, Q n (p u) ^ 2 ∂μ) = ∫⁻ u, ENNReal.ofReal (Q n (p u) ^ 2) ∂μ := by
  have hq : Integrable (fun u => Q n (p u) ^ 2) μ := by
    simp only [sq]
    exact integrable_Q_mul hp (integrable_Q hp n) n
  exact ofReal_integral_eq_lintegral_ofReal hq (ae_of_all _ fun _ => sq_nonneg _)

private theorem fatou_Q {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : Ω → ℝ} {r : ℝ} (hp : Measurable p)
    (hd : Tendsto (fun n => ∫ u, Q n (p u) ^ 2 ∂μ) atTop (𝓝 r)) :
    Integrable (fun u => p u ^ 2) μ := by
  let G (n : ℕ) (u : Ω) := ENNReal.ofReal (Q n (p u) ^ 2)
  have hi : Tendsto (fun n => ∫⁻ u, G n u ∂μ) atTop (𝓝 (ENNReal.ofReal r)) :=
    (ENNReal.tendsto_ofReal hd).congr fun n => integral_Q_sq hp n
  have hg (n : ℕ) : Measurable (G n) := by
    unfold G
    exact (((measurable_Q n).comp hp).pow_const (2 : ℕ)).ennreal_ofReal
  have hl (u : Ω) : Tendsto (fun n => G n u) atTop (𝓝 (ENNReal.ofReal (p u ^ 2))) :=
    ENNReal.tendsto_ofReal ((tendsto_Q (p u)).pow (2 : ℕ))
  have hm : Measurable (fun u => p u ^ 2) := by fun_prop
  have hn : 0 ≤ᵐ[μ] (fun u => p u ^ 2) := ae_of_all μ fun u => sq_nonneg _
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩
  exact lt_of_le_of_lt (fatou_bound G (fun u => ENNReal.ofReal (p u ^ 2))
    (ENNReal.ofReal r) hg hl hi) ENNReal.ofReal_lt_top

private theorem diagonal_limit (e : ℕ → ℕ → ℝ) (r : ℝ)
    (h : Tendsto (fun i : ℕ × ℕ => e i.1 i.2) atTop (𝓝 r)) :
    Tendsto (fun n => e n n) atTop (𝓝 r) :=
  h.comp tendsto_atTop_diagonal

/-- Convergence of the diagonal energies bounds the second moment by Fatou.
No moment assumption on the given realization is needed. -/
theorem integrable_of_sqInt {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : Ω → ℝ}
    (antiP : ∀ s t, s ≤ t → R (P s ⊓ P t) = R (P t)) (hp : Measurable p)
    (tailP : ∀ s, μ.real {u | s ≤ p u} = R (P s)) (h2 : SqInt R P) :
    Integrable (fun u => p u ^ 2) μ := by
  obtain ⟨r, hr⟩ := h2
  have hd := diagonal_limit (cross R P P) r hr
  have he : (fun n => cross R P P n n) = (fun n => ∫ u, Q n (p u) ^ 2 ∂μ) :=
    funext (clipped_diagonal antiP hp tailP)
  rw [he] at hd
  exact fatou_Q hp hd

end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Exterior SevenModel SmallImage SmallImage.RankMetric Filter Topology Finset
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

open TailPair MeasureTheory
theorem filtration_iff (X : Family3) :
    Filtration F hF X ↔ Admissible F hF X ∧ Exhausts (Rk F hF ∘ X) := by
  refine ⟨fun h => ⟨h.admissible,h.ends⟩,?_⟩
  rintro ⟨h,e⟩
  have a := nested_pair h.nested h.nested
  obtain ⟨μ,hμ,p,_⟩ := a.plane_law e e h.closed h.closed
  letI := hμ
  have p' : ∀ s, μ.real {z | s ≤ z.1} = (Rk F hF ∘ X) s := p
  exact ⟨h.nested,h.closed,e,(tails_iff measurable_fst p').mpr
    (integrable_of_sqInt a.antiP measurable_fst p' h.finite)⟩

theorem model_filtration (g : Frames) (w : Weight) :
    Filtration F hF (levels g w) :=
  (filtration_iff F hF _).mpr ⟨model_admissible F hF g w,level_tails F hF g w⟩

/-- The metric midpoint inequality for the iterated defect integral,
simultaneously for every external test, with the exact rectangle cut identity. -/
theorem metric_midpoint (g k : Frames) (w v : Weight) :
    ∃ (u : Frames) (σ : Equiv.Perm (Fin 3)),
      upperSpan w u.val = upperSpan w g.val ∧
      upperSpan (v ∘ σ) u.val = upperSpan v k.val ∧
      MetricMidpoint F hF (levels g w) (levels k v) (levels u (mid w (v ∘ σ))) ∧
      ∀ (t : ℝ) (V : FieldFamily),
        group (rankData F hF) V ≤ group (rankData F hF) (levels u (mid w (v ∘ σ)) (t/2)) ↔
          gridBelow F hF (levels g w) (levels k v) t V := by
  obtain ⟨u,σ,hx,hy,hm,hg⟩ := model_midpoint F hF g k w v
  refine ⟨u,σ,hx,hy,?_,hg⟩
  intro P hp
  have x := model_filtration F hF g w
  have y := model_filtration F hF k v
  rw [hp.distance (model_filtration F hF u _),hp.distance x,hp.distance y,x.distance y]
  exact hm P hp.nested hp.admissible.finite

theorem unique_metric_midpoint (g k : Frames) (w v : Weight) :
    ∃ M : Family3, Filtration F hF M ∧ MetricMidpoint F hF (levels g w) (levels k v) M ∧
      (∀ N, Filtration F hF N → MetricMidpoint F hF (levels g w) (levels k v) N → Same F hF M N) ∧
      ∀ (t : ℝ) (V : FieldFamily),
        group (rankData F hF) V ≤ group (rankData F hF) (M (t/2)) ↔
          gridBelow F hF (levels g w) (levels k v) t V := by
  obtain ⟨u,σ,_,_,hm,hg⟩ := metric_midpoint F hF g k w v
  have ha := model_filtration F hF u (mid w (v ∘ σ))
  exact ⟨_, ha, hm, fun _ hn hn' => metric_unique F hF (model_filtration F hF g w)
    (model_filtration F hF k v) ha hn hm hn', hg⟩

#print axioms tails_iff
#print axioms integrable_of_sqInt
#print axioms Law.defect_metric
#print axioms filtration_iff
#print axioms model_filtration
#print axioms metric_midpoint
#print axioms unique_metric_midpoint
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Exterior SevenModel SmallImage SmallImage.RankMetric Filter Topology
noncomputable section

section Sequences
variable {E O : ℕ → Type} [∀ n, AddCommGroup (E n)] [∀ n, Finite (E n)]
    [∀ n, Finite (O n)] (D : Data O E)

private theorem down_criterion (u : ℕ → Family E)
    (hm : Antitone fun n => group D (u n)) (V : Family E)
    (hl : ∀ n, group D V ≤ group D (u n)) :
    Tendsto (fun n => rank D (u n)) atTop (𝓝 (rank D V)) ↔
      ∀ W, (∀ n, group D W ≤ group D (u n)) → group D W ≤ group D V := by
  obtain ⟨x, hx, hu, _⟩ := decreasing (fun n => point D (u n)) hm
  have he := dimension_tendsto hu
  simp only [dim_point] at he
  have hv : point D V ≤ x := hx.2 (by rintro _ ⟨n, rfl⟩; exact hl n)
  have hxu (n : ℕ) : group D (rep x) ≤ group D (u n) := by
    rw [rep_val]
    exact hx.1 (Set.mem_range_self n)
  constructor
  · intro h W hw
    have hh : dimension x = dimension (point D V) := by
      rw [dim_point]
      exact tendsto_nhds_unique he h
    have e : point D V = x := dist_eq_zero.mp (by rw [(le_iff_dist _ _).mp hv, hh, sub_self])
    change point D W ≤ point D V
    rw [e]
    exact hx.2 (by rintro _ ⟨n, rfl⟩; exact hw n)
  · intro h
    have hv' := h _ hxu
    rw [rep_val] at hv'
    have e : x = point D V := le_antisymm hv' hv
    rwa [e, dim_point] at he

private theorem up_criterion (u : ℕ → Family E)
    (hm : Monotone fun n => group D (u n)) (V : Family E)
    (hl : ∀ n, group D (u n) ≤ group D V) :
    Tendsto (fun n => rank D (u n)) atTop (𝓝 (rank D V)) ↔
      ∀ W, (∀ n, group D (u n) ≤ group D W) → group D V ≤ group D W := by
  obtain ⟨x, hx, hu, _⟩ := increasing (fun n => point D (u n)) hm
  have he := dimension_tendsto hu
  simp only [dim_point] at he
  have hv : x ≤ point D V := hx.2 (by rintro _ ⟨n, rfl⟩; exact hl n)
  have hxu (n : ℕ) : group D (u n) ≤ group D (rep x) := by
    rw [rep_val]
    exact hx.1 (Set.mem_range_self n)
  constructor
  · intro h W hw
    have hh : dimension x = dimension (point D V) := by
      rw [dim_point]
      exact tendsto_nhds_unique he h
    have e : x = point D V := dist_eq_zero.mp (by rw [(le_iff_dist _ _).mp hv, hh, sub_self])
    change point D V ≤ point D W
    rw [← e]
    exact hx.2 (by rintro _ ⟨n, rfl⟩; exact hw n)
  · intro h
    have hv' := h _ hxu
    rw [rep_val] at hv'
    have e : x = point D V := le_antisymm hv hv'
    rwa [e, dim_point] at he

omit [∀ n, Finite (E n)] in
private theorem group_full : group D ⊤ = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨f, hf⟩ := QuotientAddGroup.mk'_surjective _ v
  exact ⟨f, fun _ _ => trivial, hf⟩

omit [∀ n, Finite (E n)] in
private theorem group_empty : group D ⊥ = ⊥ := by
  apply le_bot_iff.mp
  rintro _ ⟨f, hf, rfl⟩
  have h : f = 0 := funext fun n => funext fun w => hf n w
  rw [h, map_zero]
  exact zero_mem _

omit [∀ n, Finite (O n)] in
private theorem rank_empty : rank D ⊥ = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (limit_rank D ⊥) tendsto_const_nhds
  filter_upwards with n
  change rate (Nat.card (⊥ : AddSubgroup (E n))) (D.b n) = 0
  simp [rate]

end Sequences

variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

/-- The order tests quantify only over represented subspaces. Under nesting
each cut is already a lower bound for the preceding cuts. -/
structure OrderCuts (X : Family3) : Prop where
  closed : ∀ t : ℝ, ∀ V : FieldFamily,
    (∀ s < t, group (rankData F hF) V ≤ group (rankData F hF) (X s)) →
    group (rankData F hF) V ≤ group (rankData F hF) (X t)
  infimum : ∀ V : FieldFamily,
    (∀ t, group (rankData F hF) V ≤ group (rankData F hF) (X t)) →
    group (rankData F hF) V = ⊥
  supremum : ∀ V : FieldFamily,
    (∀ t, group (rankData F hF) (X t) ≤ group (rankData F hF) V) →
    group (rankData F hF) V = ⊤

variable {X : Family3}

private theorem cut_order (h : Nested F hF X) (t : ℝ) :
    Tendsto (fun d : ℝ => Rk F hF (X (t-d))) (𝓝[>] 0) (𝓝 (Rk F hF (X t))) ↔
      ∀ V : FieldFamily, (∀ s < t, group (rankData F hF) V ≤ group (rankData F hF) (X s)) →
        group (rankData F hF) V ≤ group (rankData F hF) (X t) := by
  let d := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by unfold d; positivity
  have he : Tendsto d atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hd⟩
  have hm : Antitone fun n => group (rankData F hF) (X (t - d n)) := by
    intro i j hij
    apply h
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hij) 1)) _
  have hc := down_criterion (rankData F hF) (fun n => X (t - d n)) hm (X t)
    (fun n => h (sub_le_self _ (hd n).le))
  constructor
  · intro hl V hv
    exact hc.mp (hl.comp he) V (fun n => hv _ (sub_lt_self _ (hd n)))
  · intro ho
    have hs := hc.mpr (by
      intro W hw
      apply ho
      intro s hs
      obtain ⟨n, hn⟩ := (he.mono_right nhdsWithin_le_nhds |>.eventually
        (gt_mem_nhds (sub_pos.mpr hs))).exists
      exact (hw n).trans (h (by linarith : s ≤ t - d n)))
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ha.trans_le (rank_le _ (h (sub_le_self t (show 0 < r from hr).le)))
    · obtain ⟨n, hn⟩ := (hs.eventually (gt_mem_nhds hb)).exists
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hd n))] with r hr
      exact lt_of_le_of_lt (rank_le _ (h (sub_le_sub_left (show r < d n from hr).le t))) hn

private theorem infimum_order (h : Nested F hF X) :
    Tendsto (Rk F hF ∘ X) atTop (𝓝 0) ↔
      ∀ V : FieldFamily, (∀ t, group (rankData F hF) V ≤ group (rankData F hF) (X t)) →
        group (rankData F hF) V = ⊥ := by
  let D := rankData F hF
  have hc := down_criterion D (fun n => X n)
    (fun _ _ hij => h (Nat.cast_le.mpr hij)) ⊥ (fun _ => group_mono _ bot_le)
  rw [rank_empty, group_empty] at hc
  constructor
  · intro hl V hv
    exact le_bot_iff.mp (hc.mp (hl.comp tendsto_natCast_atTop_atTop) V (fun n => hv n))
  · intro ho
    have hs := hc.mpr (by
      intro W hw
      apply le_bot_iff.mpr
      apply ho
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact (hw n).trans (h hn))
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
    · exact Eventually.of_forall fun t => ha.trans_le ((nested_pair h h).pbound t).1
    · obtain ⟨n, hn⟩ := (hs.eventually (gt_mem_nhds hb)).exists
      exact (eventually_ge_atTop (n : ℝ)).mono fun t ht => lt_of_le_of_lt (rank_le _ (h ht)) hn

private theorem supremum_order (h : Nested F hF X) :
    Tendsto (fun K : ℝ => Rk F hF (X (-K))) atTop (𝓝 1) ↔
      ∀ V : FieldFamily, (∀ t, group (rankData F hF) (X t) ≤ group (rankData F hF) V) →
        group (rankData F hF) V = ⊤ := by
  let D := rankData F hF
  have hc := up_criterion D (fun n => X (-n))
    (fun _ _ hij => h (neg_le_neg (Nat.cast_le.mpr hij))) ⊤ (fun _ => group_mono _ le_top)
  rw [mass_one D (fun _ => rfl), group_full] at hc
  constructor
  · intro hl V hv
    exact top_le_iff.mp (hc.mp (hl.comp tendsto_natCast_atTop_atTop) V (fun n => hv _))
  · intro ho
    have hs := hc.mpr (by
      intro W hw
      apply top_le_iff.mpr
      apply ho
      intro t
      obtain ⟨n, hn⟩ := exists_nat_ge (-t)
      exact (h (neg_le.mp hn)).trans (hw n))
    refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨n, hn⟩ := (hs.eventually (lt_mem_nhds ha)).exists
      exact (eventually_ge_atTop (n : ℝ)).mono fun t ht => lt_of_lt_of_le hn
        (rank_le _ (h (neg_le_neg ht)))
    · exact Eventually.of_forall fun t => lt_of_le_of_lt ((nested_pair h h).pbound (-t)).2 hb

/-- The order description and the rank description coincide for nested cuts.
The descending and ascending chains are taken in the represented lattice. -/
theorem orderCuts_iff (h : Nested F hF X) :
    OrderCuts F hF X ↔ ClosedCuts F hF X ∧ TailPair.Exhausts (Rk F hF ∘ X) := by
  constructor
  · intro ho
    exact ⟨fun t => (cut_order F hF h t).mpr (ho.closed t),
      (infimum_order F hF h).mpr ho.infimum, (supremum_order F hF h).mpr ho.supremum⟩
  · rintro ⟨hc, hi, hs⟩
    exact ⟨fun t => (cut_order F hF h t).mp (hc t),
      (infimum_order F hF h).mp hi, (supremum_order F hF h).mp hs⟩

#print axioms orderCuts_iff
end
end Graviterra.Midpoint

namespace Graviterra.Midpoint
open Exterior SevenModel SmallImage SmallImage.RankMetric Filter Topology Finset
noncomputable section
variable (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)

theorem filtration_order_iff (X : Family3) :
    Filtration F hF X ↔ Nested F hF X ∧ OrderCuts F hF X ∧ Tails (Rk F hF ∘ X) := by
  refine ⟨fun h => ⟨h.nested,(orderCuts_iff F hF h.nested).mpr ⟨h.left,h.ends⟩,h.tails⟩,?_⟩
  rintro ⟨h,o,t⟩
  obtain ⟨l,e⟩ := (orderCuts_iff F hF h).mp o
  exact ⟨h,l,e,t⟩

/-- The definition with order cuts and weighted tails stated directly on
the external test. The same midpoint works for all such tests. -/
theorem midpoint_for_all_tests (g k : Frames) (w v : Weight) :
    ∃ M : Family3, Filtration F hF M ∧
      (∀ P : Family3, Nested F hF P → OrderCuts F hF P → Tails (Rk F hF ∘ P) →
        defectSq (Rk F hF) P M ≤
          (defectSq (Rk F hF) P (levels g w) + defectSq (Rk F hF) P (levels k v))/2 -
          defectSq (Rk F hF) (levels g w) (levels k v)/4) ∧
      (∀ N, Filtration F hF N → MetricMidpoint F hF (levels g w) (levels k v) N → Same F hF M N) ∧
      ∀ (t : ℝ) (V : FieldFamily),
        group (rankData F hF) V ≤ group (rankData F hF) (M (t/2)) ↔
          gridBelow F hF (levels g w) (levels k v) t V := by
  obtain ⟨M,hm,midpoint,uniq,grid⟩ := unique_metric_midpoint F hF g k w v
  exact ⟨M,hm,fun P h o t => midpoint P ((filtration_order_iff F hF P).mpr ⟨h,o,t⟩),uniq,grid⟩

#print axioms filtration_order_iff
#print axioms midpoint_for_all_tests
end
end Graviterra.Midpoint
