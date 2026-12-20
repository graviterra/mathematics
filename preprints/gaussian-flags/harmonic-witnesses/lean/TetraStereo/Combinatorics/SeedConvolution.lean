import TetraStereo.Combinatorics.HarmonicSelection

/-! Unequal coefficients on the two sides of one paired observation.
A zero coefficient has the same meaning as any other coefficient.
Only the one-slot law and disjoint addition are used. -/
namespace Graviterra.Seed
open MeasureTheory ProbabilityTheory Harmonic RankForcing
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {μ : Measure ℝ} [IsProbabilityMeasure μ]

abbrev Plane := ℝ × ℝ

def atom (μ : Measure ℝ) (a b : ℝ) : Measure Plane :=
  μ.map fun x => (a*x,b*x)

def plus (P Q : Measure Plane) : Measure Plane :=
  (P.prod Q).map fun z => z.1 + z.2

/-- This is the disjoint-sum identity with independent paired inputs,
specialized to adding one further slot. -/
theorem weights (a b : ι → ℝ) (law : Finset ι → Measure Plane)
    (empty : law ∅ = Measure.dirac 0)
    (add : ∀ i s, i ∉ s → law (insert i s) = plus (atom μ (a i) (b i)) (law s)) :
    law Finset.univ = joint μ a b := by
  let P := Measure.pi (fun _ : ι => μ)
  let X (i : ι) (x : ι → ℝ) : Plane := (a i * x i,b i * x i)
  have meas (i : ι) : Measurable (X i) := by unfold X; fun_prop
  have independent : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : ι => μ) (X := fun i t => (a i*t,b i*t)) (by intro; fun_prop)
  have one (i : ι) : P.map (X i) = atom μ (a i) (b i) := by
    have proj : MeasurePreserving (fun x : ι → ℝ => x i) P μ :=
      measurePreserving_eval (fun _ : ι => μ) i
    change P.map ((fun t => (a i*t,b i*t)) ∘ (fun x => x i)) = _
    rw [← Measure.map_map (by fun_prop) proj.measurable,proj.map_eq]
    rfl
  have partial_eq (s : Finset ι) : law s = P.map (∑ i ∈ s, X i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [empty,Finset.sum_empty]
      change _ = P.map (fun _ => (0 : Plane))
      rw [Measure.map_const,measure_univ,one_smul]
    | @insert i s hi ih =>
      have m : Measurable (∑ j ∈ s, X j) := by
        simp only [show (∑ j ∈ s, X j) = fun x => ∑ j ∈ s, X j x by
          funext; rw [Finset.sum_apply]]
        exact Finset.measurable_fun_sum _ (fun j _ => meas j)
      have eq := (indepFun_iff_map_prod_eq_prod_map_map (meas i).aemeasurable
        m.aemeasurable).mp (independent.indepFun_finset_sum_of_notMem meas hi).symm
      rw [add i s hi,ih,plus,← one i,← eq,Measure.map_map (by fun_prop)
        ((meas i).prodMk m),Finset.sum_insert hi]
      rfl
  rw [partial_eq,joint]
  congr 1
  funext x
  ext <;> simp [Finset.sum_apply, X,score,Prod.fst_sum,Prod.snd_sum]

theorem padded (n q : ℕ) (law : Finset (Fin (q*(n+1))) → Measure Plane)
    (empty : law ∅ = Measure.dirac 0)
    (add : ∀ i s, i ∉ s → law (insert i s) =
      plus (atom μ (HarmonicCopy.padded (n+1) i) (HarmonicCopy.copy (n+1) q i)) (law s)) :
    law Finset.univ = coupling μ (n+1) q :=
  weights (ι := Fin (q*(n+1))) (fun i => HarmonicCopy.padded (n+1) i) (fun i => HarmonicCopy.copy (n+1) q i)
    law empty add

/-- When the given chart is a joint rank measure, its first, second
and simultaneous cut masses are consequences of the same convolution. -/
theorem chartCuts (n q : ℕ) (hq : 0 < q) (a : ℝ)
    (law : Finset (Fin (q*(n+1))) → Measure Plane)
    (empty : law ∅ = Measure.dirac 0)
    (add : ∀ i s, i ∉ s → law (insert i s) =
      plus (atom μ (HarmonicCopy.padded (n+1) i) (HarmonicCopy.copy (n+1) q i)) (law s)) :
    (law Finset.univ).real {z | a ≤ z.1} =
        (row μ (weight n) : Measure ℝ).real (Set.Ici a) ∧
    (law Finset.univ).real {z | a ≤ z.2} =
        (row (row μ (weight n) : Measure ℝ) (equal q) : Measure ℝ).real (Set.Ici a) ∧
    (law Finset.univ).real {z | a ≤ z.1 ∧ a ≤ z.2} =
        (coupling μ (n+1) q).real {z | a ≤ z.1 ∧ a ≤ z.2} := by
  rw [padded n q law empty add]
  refine ⟨?_,?_,rfl⟩
  · rw [← sourceLaw (μ := μ) n hq, map_measureReal_apply measurable_fst measurableSet_Ici]
    rfl
  · rw [← replicaLaw (μ := μ) n q, map_measureReal_apply measurable_snd measurableSet_Ici]
    rfl

#print axioms chartCuts
#print axioms weights
#print axioms padded
end
end Graviterra.Seed
