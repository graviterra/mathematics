import TetraStereo.Combinatorics.AlphabetVariation
import TetraStereo.Combinatorics.RankLimit

/-! Use a common list of loss times. The initial signed contribution is
identical. Only nonnegative durations remain. Metric inputs are the
two-flag estimate, dilation and midpoint contraction. -/
namespace Graviterra.Alphabet
open Real
noncomputable section

variable {F I A X Y : Type} [PseudoMetricSpace F]

def assemble (combine : F → F → F) (base : F) (f : I → F) : List I → F
  | [] => base
  | i :: rest => combine (f i) (assemble combine base f rest)

theorem assembleBound (combine : F → F → F)
    (contract : ∀ x y u v, dist (combine x u) (combine y v) ≤ dist x y + dist u v)
    (base : F) (f g : I → F) (weight : I → ℝ) {r : ℝ}
    (h : ∀ i, dist (f i) (g i) ≤ weight i * r) (L : List I) :
    dist (assemble combine base f L) (assemble combine base g L) ≤ (L.map weight).sum * r := by
  induction L with
  | nil => simp [assemble]
  | cons i L ih =>
    rw [assemble,assemble,List.map_cons,List.sum_cons,add_mul]
    exact (contract _ _ _ _).trans (add_le_add (h i) ih)

def scaled (scale : ℝ → F → F) (weight : I → ℝ) (n : ℕ) (f : I → F) (i : I) :=
  scale (weight i / √(n:ℝ)) (f i)

/-- Squared distance is at most 2 V T² / sqrt n if all variations are
at most V sqrt n and T is the total duration. The two signed initial
terms do not need to be positive. They only need to agree. -/
theorem flagBound [Fintype A] {n : ℕ} (hn : 0 < n) {V : ℝ} (hv : 0 ≤ V)
    (combine : F → F → F)
    (contract : ∀ x y u v, dist (combine x u) (combine y v) ≤ dist x y + dist u v)
    (scale : ℝ → F → F) (dilate : ∀ t ≥ 0, ∀ x y, dist (scale t x) (scale t y) ≤ t * dist x y)
    (base : F) (f g : I → F) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (L : List I)
    (x : I → A → X) (y : I → A → Y)
    (edge : ∀ i, dist (f i) (g i) ^ 2 ≤ 2 * variation (x i) (y i))
    (levels : ∀ i, variation (x i) (y i) ≤ V * √(n:ℝ)) :
    dist (assemble combine base (scaled scale w n f) L)
      (assemble combine base (scaled scale w n g) L) ^ 2 ≤
      2 * V * (L.map w).sum ^ 2 / √(n:ℝ) := by
  have h (i : I) : dist (f i) (g i) ≤ √(2 * V * √(n:ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    exact (edge i).trans (by linarith only [levels i])
  have z (i : I) : dist (scaled scale w n f i) (scaled scale w n g i) ≤
      w i * (√(2 * V * √(n:ℝ)) / √(n:ℝ)) := by
    have hi := div_nonneg (hw i) (sqrt_nonneg (n:ℝ))
    refine (dilate _ hi _ _).trans ((mul_le_mul_of_nonneg_left (h i) hi).trans_eq ?_)
    ring
  refine (pow_le_pow_left₀ dist_nonneg (assembleBound combine contract base _ _ w z L) 2).trans_eq ?_
  rw [mul_pow,div_pow,Real.sq_sqrt (by positivity)]
  have p : 0 < √(n:ℝ) := by positivity
  field_simp

/-- The geometric ratio for a doubling of block length. -/
def rate : ℝ := (2:ℝ) ^ (-(1:ℝ)/6)

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem rate_lt : rate < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem rate_cube (k : ℕ) : (rate ^ k)^3 = 1 / √((2^k:ℕ):ℝ) := by
  unfold rate
  rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_mul_natCast (by norm_num),
    Nat.cast_pow,Nat.cast_ofNat,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by norm_num),
    one_div,← Real.rpow_neg (by norm_num)]
  congr 1
  ring

/-- The flag estimate and the small-interval cut inequality give a
geometric bound on a single cut. -/
theorem cutStep {k : ℕ} {E V T a err : ℝ}
    (metric : E ≤ 2 * V * T^2 / √((2^k:ℕ):ℝ))
    (cut : err ≤ a * rate^k + E / (rate^k)^2) :
    err ≤ (a + 2 * V * T^2) * rate^k := by
  apply RankLimit.balance (pow_pos rate_pos _) _ cut
  rw [rate_cube,← mul_div_assoc,mul_one]
  exact metric

/-- Sum over the occurrences of cuts in the term. Each occurrence has
its own constants and can appear repeatedly. -/
def rankDiagram {T : Type} (read : T → ℕ → ℝ) (tests : T → Finset I)
    (V duration a : I → ℝ) (E err : I → ℕ → ℝ)
    (metric : ∀ i k, E i k ≤ 2 * V i * (duration i)^2 / √((2^k:ℕ):ℝ))
    (cut : ∀ i k, err i k ≤ a i * rate^k + E i k / (rate^k)^2)
    (step : ∀ t k, dist (read t k) (read t (k+1)) ≤ ∑ i ∈ tests t, err i k) :
    RankLimit.Diagram T where
  read := read
  rate := rate
  small := rate_lt
  K t := ∑ i ∈ tests t, (a i + 2 * V i * (duration i)^2)
  step t k := by
    rw [Finset.sum_mul]
    exact (step t k).trans (Finset.sum_le_sum fun i _ => cutStep (metric i k) (cut i k))

#print axioms flagBound
#print axioms rate_cube
#print axioms cutStep
#print axioms rankDiagram
end
end Graviterra.Alphabet
