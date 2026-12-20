import TetraStereo.Combinatorics.GridMetricInside
import TetraStereo.Combinatorics.CubeChart

/-! # Constructing the metric cone on rank flags

The two-flag expectation supplies the radial identity by expansion.
Conditioning on the test flag gives the global comparison inequality.
No angular or Gaussian identity is an input.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory Set Replication
open scoped Topology
noncomputable section

variable {L : Type*} [CompleteLattice L] {R : Rank L} (G : Geometry R) (A B P : Flag R)

def origin : Flag R :=
  ofScore (μ := Measure.dirac (0:ℝ)) R (fun t => if t ≤ 0 then ⊤ else ⊥)
    (by intro p q h; dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | linarith)
    (fun _ => 0) measurable_const (memLp_const 0)
    (by intro t; by_cases e : t ≤ 0 <;> simp [e,G.top,G.bot])

def scale (a : ℝ) (F : Flag R) : Flag R :=
  if ha : 0 < a then
    ofScore R (fun t => F.cut (t/a)) (fun _ _ e => F.anti (div_le_div_of_nonneg_right e ha.le))
      (fun z : Plane => a*z.1) (by fun_prop) ((leftLp G F F).const_mul a)
      (fun t => by rw [xmass G F F]; simp only [div_le_iff₀' ha])
  else origin G

theorem scaledCut {a : ℝ} (ha : 0 < a) (t : ℝ) :
    (scale G a A).cut t = A.cut (t/a) := by rw [scale, dif_pos ha]; rfl

theorem twice_half : scale G 2 (half G A B) = plus G A B := by
  apply Flag.ext
  intro t
  rw [scaledCut G _ (by norm_num : (0:ℝ) < 2)]
  change sumCut A.cut B.cut (2*(t/2)) = sumCut A.cut B.cut t
  ring_nf

theorem energy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Ω → ℝ} (mx : Measurable x) (mass : ∀ p, R.r (A.cut p) = μ.real {z | p ≤ x z}) :
    sq G A (origin G) = ∫ z, x z ^ 2 ∂μ := by
  have h (p q : ℝ) : R.r (A.cut p ⊓ (origin G).cut q) =
      μ.real {z | p ≤ x z ∧ q ≤ 0} := by
    change R.r (_ ⊓ (if q ≤ 0 then ⊤ else ⊥)) = _
    by_cases e : q ≤ 0 <;> simp [e,mass,G.bot]
  rw [sq_map G A (origin G) mx (measurable_const (a := (0:ℝ))) h]
  simp

lemma sq_expansion :
    sq G A B = sq G A (origin G) + sq G B (origin G) - 2 * cross G A B := by
  erw [energy G A measurable_fst (xmass G A B), energy G B measurable_snd (ymass G A B),
    cross, ← integral_const_mul,
    ← integral_add (leftLp G A B).integrable_sq (rightLp G A B).integrable_sq,
    ← integral_sub ((leftLp G A B).integrable_sq.add (rightLp G A B).integrable_sq)
      (((leftLp G A B).integrable_mul (rightLp G A B)).const_mul 2), sq]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [Pi.add_apply,Pi.mul_apply]; ring)

lemma plus_energy :
    sq G (plus G A B) (origin G) =
      sq G A (origin G) + sq G B (origin G) + 2 * cross G A B := by
  erw [energy G (plus G A B) (measurable_fst.add measurable_snd)
      (sumRank G.strict G.down A.anti B.anti measurable_fst measurable_snd
        (xmass G A B) (joint G A B)),
    energy G A measurable_fst (xmass G A B), energy G B measurable_snd (ymass G A B),
    cross, ← integral_const_mul,
    ← integral_add (leftLp G A B).integrable_sq (rightLp G A B).integrable_sq,
    ← integral_add ((leftLp G A B).integrable_sq.add (rightLp G A B).integrable_sq)
      (((leftLp G A B).integrable_mul (rightLp G A B)).const_mul 2)]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [Pi.add_apply,Pi.mul_apply]; ring)

theorem radial (a : ℝ) (ha : 0 ≤ a) :
    sq G (scale G a A) B =
      a * sq G A B + (a^2-a) * sq G A (origin G) + (1-a) * sq G B (origin G) := by
  rcases ha.eq_or_lt with e|h
  · subst a
    rw [scale,dif_neg (lt_irrefl _),sq_symm G (origin G) B]
    ring
  have test (p q : ℝ) : R.r ((scale G a A).cut p ⊓ B.cut q) =
      (law G A B).real {z | p ≤ a*z.1 ∧ q ≤ z.2} := by
    rw [scaledCut G _ h, joint G A B]
    simp only [div_le_iff₀' h]
  have f := ((leftLp G A B).sub (rightLp G A B)).integrable_sq.const_mul a
  have g := (leftLp G A B).integrable_sq.const_mul (a^2-a)
  have k := (rightLp G A B).integrable_sq.const_mul (1-a)
  rw [sq_map G _ B (by fun_prop) measurable_snd test,
    energy G A measurable_fst (xmass G A B), energy G B measurable_snd (ymass G A B), sq,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  simp only [Pi.sub_apply] at f
  erw [← integral_add f g, ← integral_add (f.add g) k]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [Pi.add_apply]; ring)


/-- The midpoint inequality, including tests outside either chart. -/
theorem cat :
    4*sq G P (half G A B) ≤ 2*sq G P A + 2*sq G P B - sq G A B := by
  have m := radial G (half G A B) P 2 (by norm_num)
  have z := radial G (half G A B) (origin G) 2 (by norm_num)
  rw [twice_half,sq_symm G _ P,sq_symm G _ P] at m
  rw [twice_half, sq_same] at z
  linarith only [m,z, plus_energy G A B, sq_expansion G P (plus G A B),
    sq_expansion G A B, sq_expansion G P A, sq_expansion G P B, cross_add G P A B]

def cone : CubeChart.Cone (Flag R) where
  q := sq G
  zero := origin G
  mid := half G
  scale := scale G
  symm := sq_symm G
  pos := cost_nonneg G
  sep := sq_sep G
  cat := cat G
  radial a h A B := radial G A B a h

theorem coneSum : (cone G).sum A B = plus G A B := twice_half G A B

theorem nonexpanding :
    sq G (plus G A P) (plus G B P) ≤ sq G A B := by
  rw [← coneSum,← coneSum]
  exact (cone G).contraction _ _ _

theorem unique (ha : 4 * sq G A P ≤ sq G A B) (hb : 4 * sq G B P ≤ sq G A B) :
    P = half G A B := (cone G).midpoint ha hb

#print axioms cat
#print axioms cone
#print axioms nonexpanding
#print axioms unique

end
end Graviterra.GridMetric
