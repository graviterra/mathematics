import TetraStereo.Combinatorics.FanoGap

namespace Graviterra.TiltGap
open Graviterra.FanoGap
noncomputable section

/-- A rational approximation from either side of the nonconstant
incidence singular value, using 3363² - 2 · 2378² = 1. -/
theorem incidence (p n : Row) :
    2 * dot (inc p) n + (3+4756/3363)*(mean p^2 + mean n^2) ≤
      3 * (mean p + mean n)^2 + 3363/2378*(energy p + energy n) := by
  have g := covariance (inc p) n (3363/2378)
  rw [(incDesign p).1,(incDesign p).2] at g
  unfold variance at g
  have h : 0 ≤ energy p := by
    unfold energy dot
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (by norm_num)
  linarith [sq_nonneg (mean n)]

theorem cross (p n : Row) :
    2 * dot (inc p) n - (2*(3+4756/3363))*(mean p * mean n) ≤
      3363/2378*(energy p + energy n) := by
  linarith [incidence p n, sq_nonneg (mean p + mean n)]

def middle (v : Three) := (v 0 + v 1 + v 2)/3

/- The line certificate uses centered pair and point means. -/
set_option maxHeartbeats 1000000 in
theorem line (x y z A C : ℝ) (v : Three) :
    align x y z v ≤ 6/13*size v + (21/5-6/13)/3*cost v +
      (13/6-5/84)*((x+y+z)/3)^2 + (5/84)*((x^2+y^2+z^2)/3) +
      2*(A-6/13*C)*middle v - 13/9*(A-6/13*C)*(x+y+z) + 13/6*(A-6/13*C)^2 := by
  let u := (v 0+v 1+v 2)/3
  let m := (x+y+z)/3
  have a := sq_nonneg (6/13*(u-C) - (m-A))
  have b := sq_nonneg (21/5*(v 0-u)+(x-m)/2)
  have c := sq_nonneg (21/5*(v 1-u)+(y-m)/2)
  have d := sq_nonneg (21/5*(v 2-u)+(z-m)/2)
  unfold u m at *
  unfold align size cost middle
  linarith

set_option maxHeartbeats 1200000 in
theorem lines (p : Row) (v : Fin 7 → Three) :
    mean (link p v) ≤ 6/13 * mean (size ∘ v) + (21/5-6/13)/3 * mean (cost ∘ v) +
      19/36 * energy p + 2 * mean p * mean (middle ∘ v) -
      6/13 * mean (middle ∘ v)^2 - 19/36 * mean p^2 := by
  have f : energy (inc p) = 2 * energy p + 7 * mean p ^ 2 := by
    have g := (incDesign p).2
    unfold variance at g
    rw [(incDesign p).1] at g
    linarith
  have m : mean (inc fun i => p i ^ 2) = 3 * energy p := by
    rw [(incDesign _).1]
    simp [energy,dot,mean,sq]
  let A := mean p
  let C := mean (middle ∘ v)
  have e (i : Fin 7) : link p v i ≤
      6/13*(size ∘ v) i + (21/5-6/13)/3*(cost ∘ v) i +
      ((13/6-5/84)/9)*(inc p i * inc p i) + 5/252*inc (fun k => p k ^ 2) i +
      2*(A-6/13*C)*(middle ∘ v) i - 13/9*(A-6/13*C)*inc p i + 13/6*(A-6/13*C)^2 := by
    simp only [link, inc, Function.comp_apply]
    linarith [line (p i) (p (i+1)) (p (i+3)) A C (v i)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => e i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
  have z : mean (link p v) ≤
      6/13*mean (size ∘ v) + (21/5-6/13)/3*mean (cost ∘ v) +
      ((13/6-5/84)/9)*energy (inc p) + 5/252*mean (inc fun k => p k ^ 2) +
      2*(A-6/13*C)*mean (middle ∘ v) - 13/9*(A-6/13*C)*mean (inc p) +
      13/6*(A-6/13*C)^2 := by
    unfold energy dot mean
    simp only [Function.comp_apply]
    linarith only [h]
  rw [f, m, (incDesign p).1] at z
  unfold A C at z
  linarith only [z]

def drift (p n : Row) (v : Fin 7 → Three) :=
  mean (middle ∘ v) - 2*mean p + 761/72*(mean p + mean n)

/- We absorb the small residual without a limiting argument. -/
set_option maxHeartbeats 500000 in
theorem weighted (p n : Row) (v : Fin 7 → Three) :
    mean (link p v) ≤ 6/13 * mean (size ∘ v) + (21/5-6/13)/3 * mean (cost ∘ v) +
      (19/36 + 1/10^7) * energy p - 761/468*(mean p * mean n) +
      100000*(drift p n v)^2 := by
  have g := covariance p p 0
  unfold variance at g
  have u := sq_nonneg (mean p - 1000000 * drift p n v)
  have t := sq_nonneg (drift p n v)
  unfold drift at u t ⊢
  linarith [lines p v, sq_nonneg (mean (middle ∘ v) - 2*mean p), sq_nonneg (mean p)]

/- The tilted certificate needs no exact minimizing metric. -/
set_option maxHeartbeats 500000 in
theorem gap {κ : Type*} [Fintype κ]
    (p n : κ → Row) (v : κ → Fin 7 → Three)
    (pos : ∑ d, energy (p d) = 1) (neg : ∑ d, energy (n d) = 1)
    (pairs : ∑ d, mean (size ∘ v d) = 2)
    (overlap : 0 ≤ ∑ d, dot (inc (p d)) (n d))
    (alignment : 2 ≤ ∑ d, mean (link (p d) (v d)))
    (balance : ∑ d, (drift (p d) (n d) (v d))^2 ≤ 1/10^12) :
    113107/5000000 < ∑ d, mean (cost ∘ v d) := by
  have w := Finset.sum_le_sum (s := Finset.univ) (fun d _ => cross (p d) (n d))
  have u := Finset.sum_le_sum (s := Finset.univ) (fun d _ => weighted (p d) (n d) (v d))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at w u
  linarith

def residual {n : ℕ} (p q : Coord n → Row) (v : Coord n → Fin 7 → Three) :
    MomentBalance.Block n := fun i j => drift (p (i,j)) (q (i,j)) (v (i,j))

/-- A bounded-below potential with tilted first variation implies the gap. -/
theorem finiteObstruction {n : ℕ} [NeZero n]
    (p q : MomentBalance.graph n → Coord n → Row)
    (v : MomentBalance.graph n → Coord n → Fin 7 → Three)
    (F : MomentBalance.graph n → ℝ)
    (hF : Continuous F) (lb : ∃ C, ∀ x, C ≤ F x)
    (variation : ∀ x, ∃ (γ : ℝ → MomentBalance.graph n) (u : MomentBalance.Pair n),
      γ 0 = x ∧ HasDerivAt (fun t => F (γ t))
        (MomentBalance.energy (residual (p x) (q x) (v x))) 0 ∧
      HasDerivAt (fun t => (γ t).val) u 0 ∧
      MomentBalance.Velocity x.val u (residual (p x) (q x) (v x)))
    (pos : ∀ x, ∑ d, energy (p x d) = 1)
    (neg : ∀ x, ∑ d, energy (q x d) = 1)
    (pairs : ∀ x, ∑ d, mean (size ∘ v x d) = 2)
    (overlap : ∀ x, 0 ≤ ∑ d, dot (inc (p x d)) (q x d))
    (alignment : ∀ x, 2 ≤ ∑ d, mean (link (p x d) (v x d)))
    {D : ℝ} (bound : ∀ x, ∑ d, mean (cost ∘ v x d) ≤ D) :
    113107/5000000 < D := by
  obtain ⟨x,hx⟩ := MomentBalance.matrixBalance F (fun x => residual (p x) (q x) (v x))
    hF lb variation (η := 1/2000000) (by norm_num)
  have hp : 0 ≤ MomentBalance.energy (residual (p x) (q x) (v x)) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine lt_of_lt_of_le (gap _ _ _ (pos x) (neg x) (pairs x) (overlap x) (alignment x) ?_)
    (bound x)
  rw [Fintype.sum_prod_type]
  change MomentBalance.energy (residual (p x) (q x) (v x)) ≤ 1/10^12
  nlinarith [Real.sq_sqrt hp,Real.sqrt_nonneg (MomentBalance.energy (residual (p x) (q x) (v x)))]

#print axioms gap
#print axioms finiteObstruction
end
end Graviterra.TiltGap

namespace Graviterra.TiltGap
open SignedRank CommonMetric FanoGap
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V)

/-- Rank input and a potential with known derivative along the tilted
matrix direction. The inversion-graph curve is constructed internally. -/
theorem matrixGap [NeZero n]
    (P N : MomentBalance.graph n → Family V)
    (W : MomentBalance.graph n → Totals V)
    (F : Ambient n → ℝ)
    (continuous : Continuous (fun x : MomentBalance.graph n => F (first x)))
    (lb : ∃ C, ∀ x : MomentBalance.graph n, C ≤ F (first x))
    (variation : ∀ x, let H := Matrix.of (residual (rows b (P x)) (rows b (N x)) (values b (W x)));
      HasDerivAt (fun t : ℝ => F ((1 + t • H) * first x)) (∑ i, ∑ j, (H i j)^2) 0)
    (pos : ∀ x i, pair (P x i) (P x i) = 1)
    (neg : ∀ x i, pair (N x i) (N x i) = 1)
    (totals : ∀ x i j, pair (W x i j) (W x i j) = 2)
    (incident : ∀ x i, 0 ≤ pair (P x i) (N x i) ∧
      0 ≤ pair (P x (i+1)) (N x i) ∧ 0 ≤ pair (P x (i+3)) (N x i))
    (inside : ∀ x, contained (P x) (W x))
    {D : ℝ} (costs : ∀ x, averageCost (W x) ≤ D) : 113107/5000000 < D := by
  refine finiteObstruction (fun x => rows b (P x)) (fun x => rows b (N x))
    (fun x => values b (W x)) (fun x => F (first x)) continuous lb ?_
    (fun x => pointNorm b _ (pos x)) (fun x => pointNorm b _ (neg x))
    (fun x => pairNorm b _ (totals x))
    (fun x => admissible b _ _ (incident x)) (fun x => alignBound b _ _ (inside x))
    (fun x => (costBound b _).trans (costs x))
  intro x
  let H := residual (rows b (P x)) (rows b (N x)) (values b (W x))
  obtain ⟨γ,v,hz,hd,hv,he⟩ := MomentBalance.curve x H
  refine ⟨γ,v,hz,?_,hd,hv⟩
  have diff := variation x
  refine diff.congr_of_eventuallyEq ?_
  filter_upwards [he] with t ht
  exact congrArg F ht

#print axioms matrixGap
end
end Graviterra.TiltGap
