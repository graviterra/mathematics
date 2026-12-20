import TetraStereo.Combinatorics.FrameBridgeWorld
import TetraStereo.Combinatorics.ReplicationLaw

/-! # The signed slot identities from real cuts

Joint laws of relabeled flags and of scaled flags are already forced by
their cut ranks. Zero coefficients require full and empty cuts separately.
-/
namespace Graviterra.Seed
open RankForcing MeasureTheory Set
noncomputable section
variable {U : ℕ → Type} {W : Type} [AddCommGroup W] [Module ℚ W]
    {T : Table U W} {F G A B : Flag U} {μ ν : Measure Plane}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem same_rank {x y : U 1} (h : T.raw x = T.raw y) :
    T.r x = T.r y := le_antisymm (T.mono h.le) (T.mono h.ge)

theorem Measures.transfer (p : Measures T F G μ) (q : Measures T A B ν)
    (g : Motion T) (hf : ∀ x, g.f (F x) = A x) (hg : ∀ y, g.f (G y) = B y) :
    μ = ν := by
  apply Replication.ext_tails
  intro x y
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real {z | x ≤ z.1 ∧ y ≤ z.2} = ν.real {z | x ≤ z.1 ∧ y ≤ z.2}
  rw [← p.both,← q.both,← hf,← hg,← g.meet,g.rank]

theorem Measures.marginal (p : Measures T F G μ) (q : Measures T F B ν) :
    μ.map Prod.fst = ν.map Prod.fst := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) measurable_fst.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ν) measurable_fst.aemeasurable
  apply Measure.ext_of_Ici
  intro x
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (μ.map Prod.fst).real (Ici x) = (ν.map Prod.fst).real (Ici x)
  rw [map_measureReal_apply measurable_fst measurableSet_Ici,
    map_measureReal_apply measurable_fst measurableSet_Ici]
  exact (p.left x).symm.trans (q.left x)

def cutScale (T : Table U W) (c : ℝ) (F : Flag U) : Flag U :=
  fun p => if 0 < c then F (p/c) else if p ≤ 0 then T.all 1 else T.zero 1

private theorem rank_bottom (z : T.r (T.zero 1) = 0) {a : U 1} (e : T.raw a = ⊥) :
    T.r a = 0 := (same_rank (e.trans (T.rawZero 1).symm)).trans z

theorem Measures.dilate (p : Measures T F G μ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (q : Measures T (cutScale T c F) (cutScale T d G) ν)
    (z : T.r (T.zero 1) = 0) :
    ν = μ.map (fun t => (c*t.1,d*t.2)) := by
  have m : Measurable (fun t : Plane => (c*t.1,d*t.2)) := by fun_prop
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  apply Replication.ext_tails
  intro x y
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ν.real {z | x ≤ z.1 ∧ y ≤ z.2} = (μ.map _).real (Ici x ×ˢ Ici y)
  rw [← q.both,map_measureReal_apply m (measurableSet_Ici.prod measurableSet_Ici)]
  change _ = μ.real {z | x ≤ c*z.1 ∧ y ≤ d*z.2}
  rcases hc.eq_or_lt with rfl|hc <;> rcases hd.eq_or_lt with rfl|hd
  · by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0 <;> simp [cutScale,hx,hy]
    · rw [same_rank (y := T.all 1) (by simp [T.rawMeet,T.rawAll]),T.norm,Nat.cast_one]
    all_goals exact rank_bottom z (by simp [T.rawMeet,T.rawZero,T.rawAll])
  · by_cases hx : x ≤ 0
    · simp only [cutScale,lt_self_iff_false,if_false,if_pos hd,zero_mul,hx,true_and]
      rw [same_rank (y := G (y/d)) (by simp [T.rawMeet,T.rawAll]),p.right]
      simp only [div_le_iff₀ hd,mul_comm d]
    simp [cutScale,hx,hd]
    exact rank_bottom z (by simp [T.rawMeet,T.rawZero])
  · by_cases hy : y ≤ 0
    · simp only [cutScale,lt_self_iff_false,if_false,if_pos hc,zero_mul,hy,and_true]
      rw [same_rank (y := F (x/c)) (by simp [T.rawMeet,T.rawAll]),p.left]
      simp only [div_le_iff₀ hc,mul_comm c]
    simp [cutScale,hy,hc]
    exact rank_bottom z (by simp [T.rawMeet,T.rawZero])
  simp only [cutScale,if_pos hc,if_pos hd,p.both,div_le_iff₀ hc,div_le_iff₀ hd,mul_comm c,mul_comm d]

theorem Measures.repeat_fst (p : Measures T F F μ)
    (hf : Antitone (fun t => T.raw (F t))) :
    μ = μ.map (fun z => (z.1,z.1)) := by
  have m : Measurable (fun z : Plane => (z.1,z.1)) := by fun_prop
  haveI := Measure.isProbabilityMeasure_map (μ := μ) m.aemeasurable
  apply Replication.ext_tails
  intro x y
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real {z | x ≤ z.1 ∧ y ≤ z.2} = (μ.map _).real (Ici x ×ˢ Ici y)
  rw [← p.both,map_measureReal_apply m (measurableSet_Ici.prod measurableSet_Ici)]
  change _ = μ.real {z | x ≤ z.1 ∧ y ≤ z.1}
  simp only [← max_le_iff,← p.left]
  apply same_rank
  rw [T.rawMeet]
  rcases le_total x y with h|h
  · rw [max_eq_right h,inf_eq_right.mpr (hf h)]
  rw [max_eq_left h,inf_eq_left.mpr (hf h)]

theorem Measures.atom_eq (p : Measures T F F μ)
    (hf : Antitone (fun t => T.raw (F t))) (c d : ℝ) :
    μ.map (fun z => (c*z.1,d*z.2)) = atom (μ.map Prod.fst) c d := by
  conv_lhs => rw [p.repeat_fst hf]
  rw [Measure.map_map (by fun_prop) (by fun_prop),atom,Measure.map_map (by fun_prop) measurable_fst]
  rfl

#print axioms Measures.repeat_fst
#print axioms Measures.atom_eq
#print axioms Measures.transfer
#print axioms Measures.marginal
#print axioms Measures.dilate
end
end Graviterra.Seed
