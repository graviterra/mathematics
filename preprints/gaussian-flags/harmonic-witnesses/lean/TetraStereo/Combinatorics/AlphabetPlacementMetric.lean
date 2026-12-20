import TetraStereo.Combinatorics.GridMetricCone
import TetraStereo.Combinatorics.AlphabetFlag

/-!
# Applying the alphabet error estimate to actual rank flags

The inner geometry is supplied by GridMetric. Repeated halving proves the
triangle inequality for the square root of the two-flag cost. This gives
both dilation and the two-argument contraction used in the alphabet bound.
-/
namespace Graviterra.AlphabetPlacement
open GridMetric Alphabet Real Filter Topology Replication
noncomputable section
variable {L : Type} [CompleteLattice L] {R : Rank L} (G : Geometry R)

private theorem weightedAux (n : ℕ) (x y z : Flag R) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    t*(1-t)*sq G x y ≤ (1-t)*sq G z x + t*sq G z y + sq G x y * (1/4)^n := by
  induction n generalizing x y t with
  | zero =>
    rw [pow_zero,mul_one]
    have b : t * (1-t) ≤ 1 := by nlinarith
    exact (mul_le_of_le_one_left (cost_nonneg G x y) b).trans
      (le_add_of_nonneg_left (add_nonneg (mul_nonneg (by linarith) (cost_nonneg _ _ _))
        (mul_nonneg ht (cost_nonneg _ _ _))))
  | succ n ih =>
    have step (a b : Flag R) (u : ℝ) (p : 0 ≤ u) (q : 2*u ≤ 1) :
        u*(1-u)*sq G a b ≤ (1-u)*sq G z a + u*sq G z b + sq G a b * (1/4)^(n+1) := by
      have prev := ih a (half G a b) (2*u) (by linarith) q
      have h : sq G a (half G a b) = sq G a b / 4 := by
        rw [sq_symm]
        linarith only [half_left G a b]
      rw [h] at prev
      rw [pow_succ]
      linarith only [prev,mul_le_mul_of_nonneg_left (cat G a b z) p]
    rcases le_total (2*t) 1 with h|h
    · exact step x y t ht h
    · have v := step y x (1-t) (by linarith) (by linarith)
      rw [sq_symm G y x] at v
      linarith only [v]

theorem weighted (x y z : Flag R) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    t*(1-t)*sq G x y ≤ (1-t)*sq G z x + t*sq G z y := by
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num)).const_mul (sq G x y)
  have bound := ge_of_tendsto ((tendsto_const_nhds (x := (1-t)*sq G z x + t*sq G z y)).add lim)
    (Eventually.of_forall (fun n => weightedAux G n x y z t ht hu))
  simpa using bound

theorem triangle (x z y : Flag R) :
    √(sq G x y) ≤ √(sq G x z) + √(sq G z y) := by
  rw [sq_symm G x z]
  rcases (cost_nonneg G z x).eq_or_lt with h|hx
  · obtain rfl := (sq_sep G z x).mp h.symm
    simp [sq_same]
  rcases (cost_nonneg G z y).eq_or_lt with h|hy
  · obtain rfl := (sq_sep G z y).mp h.symm
    rw [sq_symm G x z,sq_same,sqrt_zero,add_zero]
  let a := √(sq G z x)
  let b := √(sq G z y)
  have p : 0 < a := sqrt_pos.mpr hx
  have q : 0 < b := sqrt_pos.mpr hy
  have k := weighted G x y z (a/(a+b)) (by positivity)
    ((div_le_one (by positivity : 0 < a+b)).mpr (by linarith))
  have pa : sq G z x = a^2 := (sq_sqrt hx.le).symm
  have pb : sq G z y = b^2 := (sq_sqrt hy.le).symm
  rw [pa,pb] at k
  field_simp at k
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  change sq G x y ≤ (a+b)^2
  apply (mul_le_mul_iff_right₀ q).mp
  linarith only [k]

def metric : MetricSpace (Flag R) where
  dist x y := √(sq G x y)
  dist_self x := by simp [sq_same]
  dist_comm x y := by rw [sq_symm]
  dist_triangle := triangle G
  eq_of_dist_eq_zero := by
    intro x y h
    exact (sq_sep G x y).mp ((sqrt_eq_zero (cost_nonneg G x y)).mp h)

theorem contract (a b c d : Flag R) :
    √(sq G (plus G a c) (plus G b d)) ≤ √(sq G a b) + √(sq G c d) := by
  refine (triangle G _ (plus G b c) _).trans (add_le_add
    (sqrt_le_sqrt (nonexpanding G a b c)) (sqrt_le_sqrt ?_))
  rw [← coneSum,← coneSum,(cone G).sum_comm b c,(cone G).sum_comm b d]
  exact (cone G).contraction _ _ _

theorem dilation (t : ℝ) (ht : 0 ≤ t) (x y : Flag R) :
    √(sq G (scale G t x) (scale G t y)) = t * √(sq G x y) := by
  change √((cone G).q ((cone G).scale t x) ((cone G).scale t y)) = _
  rw [(cone G).scaled _ ht, sqrt_mul (sq_nonneg _),sqrt_sq ht]
  rfl

theorem assembled {A X Y I : Type} [Fintype A] {n : ℕ} (hn : 0 < n) {V : ℝ} (hv : 0 ≤ V)
    (base : Flag R) (f g : I → Flag R) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (times : List I)
    (x : I → A → X) (y : I → A → Y)
    (edge : ∀ i, sq G (f i) (g i) ≤ 2 * variation (x i) (y i))
    (levels : ∀ i, variation (x i) (y i) ≤ V * √(n:ℝ)) :
    sq G (assemble (plus G) base (scaled (scale G) w n f) times)
      (assemble (plus G) base (scaled (scale G) w n g) times) ≤
      2 * V * (times.map w).sum ^ 2 / √(n:ℝ) := by
  letI := metric G
  have est := flagBound hn hv (plus G) (contract G) (scale G)
    (fun t ht a b => (dilation G t ht a b).le) base f g w hw times x y
    (fun i => (sq_sqrt (cost_nonneg G _ _)).le.trans (edge i)) levels
  exact (sq_sqrt (cost_nonneg G _ _)).symm.le.trans est

#print axioms triangle
#print axioms metric
#print axioms assembled
end
end Graviterra.AlphabetPlacement
