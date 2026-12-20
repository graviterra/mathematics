import TetraStereo.Combinatorics.GridPathPairLimit

/-! # Operations on the complete Gaussian space

The closure is stable under changes of labels, nonnegative rescaling,
metric sums and metric midpoints. These conclusions concern elements
of the same selected table throughout.
-/
namespace Graviterra.GridMetric
open Filter MeasureTheory ProbabilityTheory Replication RankForcing RankForcing.Table
  SignedSelection SignedOrbit
open scoped Topology NNReal
noncomputable section

variable {S : Rules} {h : Output S} {A B : Flag (termRank S)}
local notation "G" => realized S

theorem hullCenter (x : A ∈ generatedHull h) : average A = 0 := by
  obtain ⟨v,m⟩ := hullNormal x
  rw [average_real A (μ := gaussianReal 0 v) measurable_id'
    (memLp_id_gaussianReal' 2 (by simp)) m, integral_id_gaussianReal]

theorem hullScale (x : A ∈ generatedHull h) {c : ℝ} (hc : 0 ≤ c) :
    scale (G) c A ∈ generatedHull h := by
  obtain ⟨X,u,d⟩ := hullApprox.mp x
  refine hullApprox.mpr ⟨fun i => scale (G) c (X i),fun i => .scaled (u i) hc,?_⟩
  simp_rw [scales_both _ _ _ _ hc]
  simpa only [mul_zero] using d.const_mul (c^2)

theorem hullAdd (x : A ∈ generatedHull h) (y : B ∈ generatedHull h) :
    plus (G) A B ∈ generatedHull h := by
  obtain ⟨X,u,c⟩ := hullApprox.mp x
  obtain ⟨Y,v,d⟩ := hullApprox.mp y
  refine hullApprox.mpr ⟨fun i => plus (G) (X i) (Y i),fun i => .add (u i) (v i),?_⟩
  have e := (c.sqrt.add d.sqrt).pow 2
  rw [Real.sqrt_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at e
  refine squeeze_zero (fun i => cost_nonneg _ _ _) (fun i => ?_) e
  have comm (U V : Flag (termRank S)) : plus (G) U V = plus (G) V U :=
    Flag.ext fun _ => sumComm _ _ _
  have right : sq (G) (plus (G) A (Y i)) (plus (G) A B) ≤ sq (G) (Y i) B := by
    rw [comm A (Y i),comm A B]
    exact nonexpanding _ _ _ _
  have le := (triangle (G) (plus (G) (X i) (Y i)) (plus (G) A B) (plus (G) A (Y i))).trans
    (add_le_add (Real.sqrt_le_sqrt (nonexpanding (G) (X i) A (Y i)))
      (Real.sqrt_le_sqrt right))
  exact (Real.sqrt_le_iff.mp le).2

theorem hullMidpoint (x : A ∈ generatedHull h) (y : B ∈ generatedHull h) :
    half (G) A B ∈ generatedHull h := by
  have e : scale (G) (1/2) (plus (G) A B) = half (G) A B := by
    apply Flag.ext
    intro p
    rw [scaledCut _ _ (by norm_num : (0:ℝ) < 1/2), show p / (1/2) = 2*p by ring]
    rfl
  rw [← e]
  exact hullScale (hullAdd x y) (by norm_num)

theorem Generated.relabel (x : Generated h A) (g : Perm) :
    Generated h (act (R := S) ⟨rename g,h.action g⟩ A) := by
  let σ : Term.rankPermutations S := ⟨rename g,h.action g⟩
  induction x with
  | zero =>
    have e : act σ (origin (G)) = origin (G) := (rigid σ).zero
    rw [e]
    exact .zero
  | basic l =>
    rw [primitiveAct]
    exact .basic _
  | @scaled U c _ hc ih =>
    have e : act σ (scale (G) c U) = scale (G) c (act σ U) := (rigid σ).scale _ hc _
    rw [e]
    exact .scaled ih hc
  | add _ _ u v =>
    rw [act_add]
    exact .add u v

theorem hullRelabel (x : A ∈ generatedHull h) (g : Perm) :
    act (R := S) ⟨rename g,h.action g⟩ A ∈ generatedHull h := by
  let σ : Term.rankPermutations S := ⟨rename g,h.action g⟩
  obtain ⟨X,u,c⟩ := hullApprox.mp x
  refine hullApprox.mpr ⟨fun i => act σ (X i),fun i => (u i).relabel g,?_⟩
  exact c.congr' (Eventually.of_forall fun i => ((rigid σ).iso (X i) A).symm)

#print axioms hullCenter
#print axioms hullScale
#print axioms hullAdd
#print axioms hullMidpoint
#print axioms Generated.relabel
#print axioms hullRelabel
end
end Graviterra.GridMetric
