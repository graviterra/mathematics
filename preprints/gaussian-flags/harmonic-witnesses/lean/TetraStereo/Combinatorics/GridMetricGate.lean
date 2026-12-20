import TetraStereo.Combinatorics.GridMetricBlock

/-! # Both metric medians are fixed by the gate

Disjoint supports give a product law, so the actual triple sum has variance
three. The selected intersection lies inside each closed median. Since
both closed medians have rank one half, no continuity assertion about the
unrelaxed three-variable grid is needed.
-/
namespace Graviterra.GridMetric
open MeasureTheory Set Replication RankForcing RankForcing.Table SignedOrbit SignedSelection
  ProbabilityTheory
open scoped NNReal
noncomputable section

variable {S : Rules} (h : Output S)

def Normal (A : Flag (termRank S)) (v : ℝ≥0) :=
  ∀ t, (termRank S).r (A.cut t) = (gaussianReal 0 v).real (Ici t)

theorem normal_primitive (l : Label) : Normal (primitiveFlag h l) 1 := by
  haveI : IsProbabilityMeasure std := by unfold std; infer_instance
  obtain ⟨μ,p,f,g,j⟩ := coupleTerms (marginalPair h l l)
  let a := actual (withJoint (marginalPair h l l) f g j)
  intro t
  have m := a.xmass t
  have e : μ.real {z | t ≤ z.1} = std.real (Ici t) := by
    rw [← f,map_measureReal_apply measurable_fst measurableSet_Ici]; rfl
  exact m.trans e

variable {b c : Finset ℕ} {A B : Flag (termRank S)}

include h in
theorem disjointLaw (d : Disjoint b c) (u : Based b A) (v : Based c B)
    {α β : Measure ℝ} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (x : ∀ t, (termRank S).r (A.cut t) = α.real (Ici t))
    (y : ∀ t, (termRank S).r (B.cut t) = β.real (Ici t)) :
    law (realized S) A B = α.prod β := by
  apply law_unique
  intro p q
  rw [blockFactor h d (u p) (v q), x, y, ← measureReal_prod_prod]
  rfl

include h in
theorem normal_sum (d : Disjoint b c) (u : Based b A) (v : Based c B)
    {x y : ℝ≥0} (m : Normal A x) (n : Normal B y) :
    Normal (plus (realized S) A B) (x+y) := by
  intro t
  have e := sumRank (realized S).strict (realized S).down A.anti B.anti measurable_fst
    measurable_snd (xmass (realized S) A B) (joint (realized S) A B) t
  rw [disjointLaw h d u v m n] at e
  refine e.trans ?_
  have cv := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := x) (v₂ := y)
  rw [zero_add,Measure.conv] at cv
  rw [← cv,map_measureReal_apply (by fun_prop) measurableSet_Ici]
  rfl

theorem normal_three (s : Bool) : Normal (total h s 1) 3 := by
  have first {i : ℕ} {b : Finset ℕ} (hi : i ∈ b) : Based b (wire h 1 i s) := by
    unfold wire
    rw [rename_one,Equiv.Perm.one_apply]
    exact basedPrimitive h (mark_supported hi _ _)
  have n (i : ℕ) : Normal (wire h 1 i s) 1 := normal_primitive h _
  have bc := normal_sum h (show Disjoint ({1} : Finset ℕ) {2} by decide)
    (first (by simp : 1 ∈ ({1} : Finset ℕ))) (first (by simp : 2 ∈ ({2} : Finset ℕ))) (n 1) (n 2)
  have x := normal_sum h (show Disjoint ({0} : Finset ℕ) {1,2} by decide)
    (first (by simp : 0 ∈ ({0} : Finset ℕ)))
    ((first (by simp : 1 ∈ ({1,2} : Finset ℕ))).plus
      (first (by simp : 2 ∈ ({1,2} : Finset ℕ)))) (n 0) bc
  norm_num at x
  exact x

theorem normal_median {x : ℝ≥0} (hx : x ≠ 0) :
    (gaussianReal 0 x).real (Ici 0) = 1/2 := by
  haveI : NoAtoms (gaussianReal 0 x) := noAtoms_gaussianReal hx
  have f := gaussianReal_map_neg (μ := 0) (v := x)
  rw [neg_zero] at f
  have s := congrArg (fun μ : Measure ℝ => μ.real (Ici 0)) f
  dsimp only at s
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici,
    show (fun x : ℝ => -x) ⁻¹' Ici 0 = Iic 0 by ext; simp] at s
  have k := measureReal_union_add_inter (μ := gaussianReal 0 x) (s := Ici 0) (t := Iic 0)
    measurableSet_Iic
  rw [show Ici (0:ℝ) ∪ Iic 0 = univ from eq_univ_of_forall fun t => le_total 0 t,
    show Ici (0:ℝ) ∩ Iic 0 = {0} by ext; simp; grind, probReal_univ,measureReal_def,
    measure_singleton, ENNReal.toReal_zero] at k
  linarith

theorem gate_metric (s : Bool) :
    (total h s 1).cut 0 = (total h s gate).cut 0 := by
  apply exact_gate
  rw [normal_three h s 0]
  exact (normal_median (by norm_num)).le

theorem gate_overlap (s : Bool) :
    (termRank S).r ((total h s 1).cut 0 ⊓ (total h s gate).cut 0) = 1/2 := by
  rw [← gate_metric,inf_idem,normal_three h s 0]
  exact normal_median (by norm_num)

#print axioms normal_sum
#print axioms normal_three
#print axioms gate_metric
#print axioms gate_overlap
end
end Graviterra.GridMetric

