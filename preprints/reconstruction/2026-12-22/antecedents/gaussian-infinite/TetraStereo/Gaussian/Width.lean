import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Rigidity from segments and triangles

Addition in C models Minkowski addition. The comparison width W is additive.
The proof derives the triangle difference-body identity from pointwise support
values. Approximation by differences of triangle sums is a geometric hypothesis.
-/

noncomputable section
namespace Gaussian.Width
open Filter Topology

variable {C : Type*} [AddCommMonoid C] {F : C → ℝ} {W : C →+ ℝ}

/-- A deficient first step would force the entire ray below its linear floor. -/
theorem segment {K S : C} {L : ℝ}
    (upper : F (K + S) - F K ≤ L)
    (decr : ∀ A, F (A + S + S) - F (A + S) ≤ F (A + S) - F A)
    (floor : ∀ n : ℕ, n * L ≤ F (K + n • S)) :
    F (K + S) = F K + L := by
  let d := F (K + S) - F K
  have step (n : ℕ) : F (K + n • S + S) - F (K + n • S) ≤ d := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc]
      exact (decr _).trans ih
  have total (n : ℕ) : F (K + n • S) ≤ F K + n * d := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc, Nat.cast_succ, add_mul, one_mul]
      linarith only [step n, ih]
  suffices L ≤ d by unfold d at this; linarith only [this, upper]
  by_contra! lt
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr lt) (F K)
  rw [nsmul_eq_mul, mul_sub] at hn
  linarith only [hn, floor n, total n]

/-- The cost of the two successive triangles is exact, so neither upper
bound can have slack. The reflected triangle E is a separate element of C. -/
theorem triangle {D E A B G : C} {s a b c : ℝ}
    (split : D + E = A + B + G) (perimeter : a + b + c = 2 * s)
    (ha : ∀ K, F (K + A) = F K + a) (hb : ∀ K, F (K + B) = F K + b)
    (hc : ∀ K, F (K + G) = F K + c)
    (direct : ∀ K, F (K + D) - F K ≤ s)
    (opposite : ∀ K, F (K + E) - F K ≤ s) (K : C) :
    F (K + D) = F K + s := by
  have h := opposite (K + D)
  rw [add_assoc, split, ← add_assoc, ← add_assoc, hc, hb, ha] at h
  linarith only [h, direct K, perimeter]

/-- The sum of the positive directed edge projections is the range
of the three vertex projections, including when vertices coincide. -/
theorem projected_range (a b c : ℝ) :
    max (max a b) c + max (max (-a) (-b)) (-c) =
      max 0 (b - a) + max 0 (c - b) + max 0 (a - c) := by
  grind

/-- Exact increments extend to every finite triangle sum. -/
theorem sums {T : Set C} (tri : ∀ D ∈ T, ∀ K, F (K + D) = F K + W D)
    {P : C} (hP : P ∈ AddSubmonoid.closure T) (K : C) :
    F (K + P) = F K + W P := by
  induction hP using AddSubmonoid.closure_induction generalizing K with
  | mem D hD => exact tri D hD K
  | zero => simp
  | add A B _ _ ha hb => rw [← add_assoc, hb, ha, map_add, add_assoc]

/-- Approximation can involve two unbounded sequences. Uniform continuity of
the defect suffices because the defect is constant along each sequence. -/
theorem of_approximation [PseudoMetricSpace C] {T : Set C}
    (tri : ∀ D ∈ T, ∀ K, F (K + D) = F K + W D)
    (continuous : UniformContinuous (fun A => F A - W A))
    {K : C} {P Q : ℕ → C}
    (hp : ∀ n, P n ∈ AddSubmonoid.closure T) (hq : ∀ n, Q n ∈ AddSubmonoid.closure T)
    (approx : Tendsto (fun n => dist (K + Q n) (P n)) atTop (𝓝 0)) :
    F K - W K = F 0 := by
  by_contra h
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp continuous _
    (dist_pos.mpr h)
  obtain ⟨n, hn⟩ := (approx.eventually (gt_mem_nhds hδ)).exists
  have h₁ : F (K + Q n) - W (K + Q n) = F K - W K := by
    rw [sums tri (hq n), map_add, add_sub_add_right_eq_sub]
  have h₂ : F (P n) - W (P n) = F 0 := by
    have h' := sums tri (hp n) 0
    rw [zero_add] at h'
    exact sub_eq_of_eq_add h'
  have bad : dist (F (K + Q n) - W (K + Q n)) (F (P n) - W (P n)) <
      dist (F K - W K) (F 0) := hclose hn
  rw [h₁, h₂] at bad
  exact (lt_irrefl _) bad

/-- Pointwise support formulas for [0,v] and conv{a,b,c}. Directions Ω
need only separate elements of C. No geometry of the norm is used. -/
structure Support (V Ω C : Type*) [AddCommGroup V] [AddCommMonoid C] where
  seg : V → C
  tri : V → V → V → C
  point : Ω → V →+ ℝ
  eval : Ω → C →+ ℝ
  separate : ∀ {K J}, (∀ u, eval u K = eval u J) → K = J
  eval_seg : ∀ u v, eval u (seg v) = max 0 (point u v)
  eval_tri : ∀ u a b c, eval u (tri a b c) = max (max (point u a) (point u b)) (point u c)

namespace Support
variable {V Ω : Type*} [AddCommGroup V] (H : Support V Ω C)

theorem difference_body (a b c : V) :
    H.tri a b c + H.tri (-a) (-b) (-c) =
      H.seg (b - a) + H.seg (c - b) + H.seg (a - c) := by
  apply H.separate
  intro u
  simp only [map_add, H.eval_tri, H.eval_seg, map_neg, map_sub]
  exact projected_range _ _ _

theorem degenerate (v : V) : H.tri 0 0 v = H.seg v := by
  apply H.separate
  intro u
  simp only [H.eval_tri, map_zero, max_self, H.eval_seg]

/-- Reflection invariance and segment calibration already determine the
comparison width of every triangle. -/
theorem semiperimeter
    (reflect : ∀ a b c, W (H.tri (-a) (-b) (-c)) = W (H.tri a b c))
    (a b c : V) :
    W (H.tri a b c) =
      (W (H.seg (b - a)) + W (H.seg (c - b)) + W (H.seg (a - c))) / 2 := by
  have h := congrArg W (H.difference_body a b c)
  simp only [map_add, reflect a b c] at h
  linarith only [h]

def triangles : Set C := { D | ∃ a b c, D = H.tri a b c }

/-- The upper bound uses only the segment values of W. Its degenerate
case bounds segment increments. The lower ray bound and diminishing
returns on segments then give their full costs. -/
theorem exact_triangle
    (reflect : ∀ a b c, W (H.tri (-a) (-b) (-c)) = W (H.tri a b c))
    (decr : ∀ A v, F (A + H.seg v + H.seg v) - F (A + H.seg v) ≤ F (A + H.seg v) - F A)
    (floor : ∀ A v (n : ℕ), n * W (H.seg v) ≤ F (A + n • H.seg v))
    (bound : ∀ A a b c, F (A + H.tri a b c) - F A ≤
      (W (H.seg (b - a)) + W (H.seg (c - b)) + W (H.seg (a - c))) / 2) :
    ∀ D ∈ H.triangles, ∀ K, F (K + D) = F K + W D := by
  have cap (a b c : V) (A : C) : F (A + H.tri a b c) - F A ≤ W (H.tri a b c) := by
    rw [H.semiperimeter reflect]
    exact bound A a b c
  have cost (v : V) (K : C) : F (K + H.seg v) = F K + W (H.seg v) := by
    have upper := cap 0 0 v K
    rw [H.degenerate] at upper
    exact segment upper (fun A => decr A v) (floor K v)
  rintro _ ⟨a, b, c, rfl⟩ K
  apply triangle (H.difference_body a b c) _ (cost _) (cost _) (cost _) (cap a b c) _ K
  · linarith only [H.semiperimeter reflect a b c]
  · intro A
    rw [← reflect a b c]
    exact cap _ _ _ _

/-- Conditional uniqueness on the whole monoid. The density input concerns
only support functions and the metric, and is independent of either width. -/
theorem rigidity [PseudoMetricSpace C]
    (zero : F 0 = 0) (cf : UniformContinuous F) (cw : UniformContinuous W)
    (reflect : ∀ a b c, W (H.tri (-a) (-b) (-c)) = W (H.tri a b c))
    (decr : ∀ A v, F (A + H.seg v + H.seg v) - F (A + H.seg v) ≤ F (A + H.seg v) - F A)
    (floor : ∀ A v (n : ℕ), n * W (H.seg v) ≤ F (A + n • H.seg v))
    (bound : ∀ A a b c, F (A + H.tri a b c) - F A ≤
      (W (H.seg (b - a)) + W (H.seg (c - b)) + W (H.seg (a - c))) / 2)
    (dense : ∀ K, ∃ P Q : ℕ → C,
      (∀ n, P n ∈ AddSubmonoid.closure H.triangles) ∧
      (∀ n, Q n ∈ AddSubmonoid.closure H.triangles) ∧
      Tendsto (fun n => dist (K + Q n) (P n)) atTop (𝓝 0)) :
    F = ⇑W := by
  funext K
  obtain ⟨P, Q, hp, hq, approx⟩ := dense K
  have tri := H.exact_triangle reflect decr floor bound
  exact sub_eq_zero.mp ((of_approximation tri (cf.sub cw) hp hq approx).trans zero)

end Support

#print axioms segment
#print axioms triangle
#print axioms projected_range
#print axioms sums
#print axioms of_approximation
#print axioms Support.difference_body
#print axioms Support.degenerate
#print axioms Support.semiperimeter
#print axioms Support.exact_triangle
#print axioms Support.rigidity

end Gaussian.Width
