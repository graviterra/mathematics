import TetraStereo.Combinatorics.GridMetricGate
import TetraStereo.Combinatorics.AlphabetPlacementCuts

/-!
# Completing standard normal readings cut by cut

No assumption on the joint laws is needed. At a fixed positive variance
the marginal estimate makes every real cut Cauchy in rank distance.
We realize all the limits in the same completed lattice. Order closure
and the marginal ranks make this a genuine flag. Taking intersections
then gives convergence of every pair of joint upper tails.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory ProbabilityTheory RankForcing RankForcing.Table SignedOrbit
  SignedSelection AlphabetPlacement
open scoped Topology
noncomputable section
variable {S : Rules} {X Y : ℕ → Flag (termRank S)} {A B : Flag (termRank S)}
local notation "D" => Table.seqTable (Term.universal S)

def CutsTo (X : ℕ → Flag (termRank S)) (A : Flag (termRank S)) :=
  ∀ t, Tendsto (fun n => cutGap (X n) A t) atTop (𝓝 0)

private lemma codeGap (A B : Flag (termRank S)) (t : ℝ) :
    (D).d ((D).code (A.cut t)) ((D).code (B.cut t)) = cutGap A B t := by
  rw [← (D).byCodes,(D).realize_code,(D).realize_code,distance,inf_comm (B.cut t)]
  change _ = (D).size _ + (D).size _ - 2 * (D).size (_ ⊓ _)
  ring

theorem CutsTo.fixed (A : Flag (termRank S)) : CutsTo (fun _ => A) A := by
  intro t
  simp only [← codeGap,(D).dSelf]
  exact tendsto_const_nhds

theorem CutsTo.joint (x : CutsTo X A) (y : CutsTo Y B) (p q : ℝ) :
    Tendsto (fun n => (termRank S).r ((X n).cut p ⊓ (Y n).cut q))
      atTop (𝓝 ((termRank S).r (A.cut p ⊓ B.cut q))) := by
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨i,hi⟩ := eventually_atTop.mp (((x p).eventually (gt_mem_nhds (half_pos he))).and
    ((y q).eventually (gt_mem_nhds (half_pos he))))
  refine ⟨i,fun j hj => ?_⟩
  rw [Real.dist_eq]
  change |(D).size (_ ⊓ _) - (D).size (_ ⊓ _)| < ε
  rw [(D).sizeInf,(D).sizeInf]
  refine ((D).rBound _ _).trans_lt (((D).dMeet _ _ _ _).trans_lt ?_)
  rw [codeGap,codeGap]
  exact (add_lt_add (hi j hj).1 (hi j hj).2).trans_eq (add_halves ε)

theorem CutsTo.tails (x : CutsTo X A) (y : CutsTo Y B) (p q : ℝ) :
    Tendsto (fun n => (law (realized S) (X n) (Y n)).real {z | p ≤ z.1 ∧ q ≤ z.2})
      atTop (𝓝 ((law (realized S) A B).real {z | p ≤ z.1 ∧ q ≤ z.2})) := by
  have h := x.joint y p q
  simp_rw [GridMetric.joint (realized S) _ _ p q] at h
  exact h

open Alphabet Real in
theorem unitCutCauchy (u : ∀ i, Normal (X i) 1)
    (c : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, sq (realized S) (X i) (X j) < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ∀ t, cutGap (X i) (X j) t < ε := by
  intro ε he
  let K : ℝ := 2 * (√(2 * π * 1))⁻¹ + 2 * 1 * 1^2
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one rate_pos.le rate_lt).const_mul K
  rw [mul_zero] at lim
  obtain ⟨n,hn⟩ := (lim.eventually (gt_mem_nhds he)).exists
  obtain ⟨k,hk⟩ := c (2 * 1 * 1^2 / √((2^n:ℕ):ℝ)) (by positivity)
  exact ⟨k,fun i hi j hj t => (gaussianGap (realized S) (X i) (X j)
    (b := 1) (v := 1) (V := 1) (T := 1) (k := n) zero_lt_one (by simp) (u i)
    (hk i hi j hj).le t).trans_lt hn⟩

theorem unitCutLimit (u : ∀ i, Normal (X i) 1)
    (c : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, sq (realized S) (X i) (X j) < ε) :
    ∃ A, Normal A 1 ∧ CutsTo X A := by
  have stable (t : ℝ) : (D).Stable (fun i => (D).code ((X i).cut t)) := by
    intro ε he
    obtain ⟨k,hk⟩ := unitCutCauchy u c ε he
    refine ⟨k,fun i hi j hj => ?_⟩
    rw [codeGap]
    exact hk i hi j hj t
  choose a ha using fun t => (Term.universal S).complete _ (stable t)
  have anti : Antitone (fun t => (D).realize (a t)) := by
    intro p q h
    exact (D).orderClosed (ha q) (ha p)
      (Eventually.of_forall fun n => (D).codeLe ((X n).anti h))
  have mass (t : ℝ) :
      (termRank S).r ((D).realize (a t)) = (gaussianReal 0 1).real (Set.Ici t) := by
    change (D).size _ = _
    rw [(D).realize_size]
    exact tendsto_nhds_unique_of_eventuallyEq ((D).converges (ha t)) tendsto_const_nhds
      (Eventually.of_forall fun n => u n t)
  let A : Flag (termRank S) := ⟨_,anti,gaussianReal 0 1,inferInstance,
    memLp_id_gaussianReal' 2 (by simp),mass⟩
  refine ⟨A,mass,fun t => ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨k,hk⟩ := ha t ε he
  refine ⟨k,fun n hn => ?_⟩
  rw [Real.dist_eq,sub_zero,← codeGap,abs_of_nonneg ((D).dLo _ _),
      ← (D).byCodes,(D).realize_code,(D).realize_code]
  change (D).distance ((X n).cut t) ((D).realize (a t)) < ε
  rw [← (D).realize_code ((X n).cut t),(D).byCodes]
  exact hk n hn

#print axioms CutsTo.fixed
#print axioms CutsTo.joint
#print axioms CutsTo.tails
#print axioms unitCutCauchy
#print axioms unitCutLimit
end
end Graviterra.GridMetric
