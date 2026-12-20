import TetraStereo.Combinatorics.SeedWindow

/-! Strip integration for a finite row. Slice by one coordinate at
a time. The remaining score can have atoms and no densities are used. -/
namespace Graviterra.Seed
open Set MeasureTheory ProbabilityTheory RankForcing.Table
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

def event (m : ℕ) (s : Finset ι) (b : ℝ) : Set (ι → ℝ) :=
  {x | (∀ j ∈ s, -(m:ℝ) ≤ x j ∧ x j < m) ∧ b + s.card/(m:ℝ) ≤ ∑ j ∈ s, x j}

def clip (m : ℕ) (j : ι) (k : ℤ) : Set (ι → ℝ) :=
  {x | (k:ℝ)/m ≤ x j ∧ x j < ((k:ℝ)+1)/m}

omit [Fintype ι] in
theorem slice {s : Finset ι} {j : ι} (hj : j ∉ s) (m : ℕ) (b : ℝ) (k : ℤ) :
    event m (insert j s) b ∩ clip m j k ⊆
      clip m j k ∩ event m s (b - (k:ℝ)/m) := by
  rintro x ⟨⟨h,u⟩,v⟩
  refine ⟨v,(fun i hi => h i (Finset.mem_insert_of_mem hi)),?_⟩
  rw [Finset.sum_insert hj,Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_div] at u
  have w := v.2
  rw [add_div] at w
  linarith

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

abbrev iid (μ : Measure ℝ) (ι : Type) [Fintype ι] := Measure.pi (fun _ : ι => μ)

omit [DecidableEq ι] in
theorem sliceIndependent {s : Finset ι} {j : ι} (hj : j ∉ s) (m : ℕ) (b : ℝ) (k : ℤ) :
    (iid μ ι).real (clip m j k ∩ event m s b) =
      μ.real (Ico ((k:ℝ)/m) (((k:ℝ)+1)/m)) * (iid μ ι).real (event m s b) := by
  let I : Finset ι := {j}
  let e : I := ⟨j,Finset.mem_singleton_self _⟩
  let E := {x : s → ℝ | (∀ l, -(m:ℝ) ≤ x l ∧ x l < m) ∧
    b + s.card/(m:ℝ) ≤ ∑ l, x l}
  have hE : MeasurableSet E := by
    have box : MeasurableSet {x : s → ℝ | ∀ l, -(m:ℝ) ≤ x l ∧ x l < m} := by
      rw [show {x : s → ℝ | ∀ l, -(m:ℝ) ≤ x l ∧ x l < m} =
        ⋂ l : s, (fun x : s → ℝ => x l) ⁻¹' Ico (-(m:ℝ)) m by ext; simp]
      exact MeasurableSet.iInter fun l => (measurable_pi_apply l)
        measurableSet_Ico
    exact box.inter (measurableSet_le measurable_const
      (Finset.measurable_fun_sum _ (fun l _ => measurable_pi_apply l)))
  have pr : (fun x : ι → ℝ => fun l : s => x l) ⁻¹' E = event m s b := by
    ext x
    simp only [E,event,mem_preimage,mem_setOf_eq]
    rw [Finset.sum_coe_sort s (fun i => x i)]
    simp
  have ind : iIndepFun (fun i (x : ι → ℝ) => x i) (iid μ ι) :=
    iIndepFun_pi (μ := fun _ : ι => μ) (X := fun _ t => t) (by intro; exact measurable_id.aemeasurable)
  have dis : Disjoint I s := Finset.disjoint_singleton_left.mpr hj
  have ii := ind.indepFun_finset I s dis (fun i => measurable_pi_apply i)
  let band := Ico ((k:ℝ)/m) (((k:ℝ)+1)/m)
  have eq := ii.measure_inter_preimage_eq_mul ((fun x : I → ℝ => x e) ⁻¹' band) E
    ((measurable_pi_apply e) measurableSet_Ico) hE
  have marginal : (iid μ ι) (clip m j k) = μ band := by
    have proj : MeasurePreserving (fun x : ι → ℝ => x j) (iid μ ι) μ :=
      measurePreserving_eval _ j
    exact proj.measure_preimage (MeasurableSet.nullMeasurableSet measurableSet_Ico)
  rw [pr] at eq
  change (iid μ ι) (clip m j k ∩ event m s b) =
    (iid μ ι) (clip m j k) * (iid μ ι) (event m s b) at eq
  simp only [measureReal_def,eq,marginal,ENNReal.toReal_mul]
  rfl

#print axioms sliceIndependent
end
end Graviterra.Seed
