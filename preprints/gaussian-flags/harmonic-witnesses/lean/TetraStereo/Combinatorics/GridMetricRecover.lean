import TetraStereo.Combinatorics.GridMetricGate

/-! # Recovering a full flag from one replicated median

If the sums on two disjoint copies have the same closed median, then
the original flags coincide. A rank comparison of one product rectangle
with one union suffices. No angular identity or bivariate Gaussian law
is used. The fresh marginal only needs strictly decreasing tails.
-/
namespace Graviterra.GridMetric
open MeasureTheory Set Replication RankForcing RankForcing.Table SignedOrbit SignedSelection
  ProbabilityTheory
open scoped NNReal
noncomputable section

variable {S : Rules} (h : Output S) {b c : Finset ℕ}

include h in
theorem rectangleUnion (dis : Disjoint b c)
    {U P V Q : (Term.universal S).seqTable.family 1}
    (u : Block b U) (p : Block b P) (v : Block c V) (q : Block c Q)
    (e : U ⊓ V ≤ P ⊔ Q) (rank : (termRank S).r Q < (termRank S).r V) : U ≤ P := by
  let R := termRank S
  have distrib : (P ⊔ U) ⊓ V = (P ⊓ V) ⊔ (U ⊓ V) := by
    have a := R.add (P ⊓ V) (U ⊓ V)
    rw [show (P ⊓ V) ⊓ (U ⊓ V) = (P ⊓ U) ⊓ V by ac_rfl] at a
    have le : (P ⊓ V) ⊔ (U ⊓ V) ≤ (P ⊔ U) ⊓ V :=
      sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
    by_contra ne
    have lt := (realized S).strict (lt_of_le_of_ne le (Ne.symm ne))
    unfold R at a
    rw [blockFactor h dis (p.inf u) v, blockFactor h dis p v,blockFactor h dis u v] at a
    rw [blockFactor h dis (p.sup u) v] at lt
    linarith only [lt,a,congrArg (fun t => t*(termRank S).r V) ((termRank S).add P U)]
  have l : (P ⊔ U) ⊓ V ≤ P ⊔ Q := by
    rw [distrib]; exact sup_le (inf_le_left.trans le_sup_left) e
  have bound := stripUpper (R := termRank S) (show P ≤ P ⊔ U from le_sup_left) l
  rw [inf_eq_right.mpr (show (P ⊔ U) ⊓ V ≤ P ⊔ U from inf_le_left),
    ← inf_assoc P (P ⊔ U) V,inf_eq_left.mpr (show P ≤ P ⊔ U from le_sup_left),
    blockFactor h dis (p.sup u) v,blockFactor h dis p v,blockFactor h dis (p.sup u) q,
    blockFactor h dis p q,← sub_mul,← sub_mul] at bound
  by_contra ne
  have pos := (realized S).strict (lt_of_le_of_ne (show P ≤ P ⊔ U from le_sup_left)
    (fun e => ne (sup_eq_left.mp e.symm)))
  exact bound.not_gt (mul_lt_mul_of_pos_left rank (sub_pos.mpr pos))

variable {A B X Y : Flag (termRank S)}

include h in
theorem medianOrder (dis : Disjoint b c) (a : Based b A) (x : Based c X)
    (p : Based b B) (y : Based c Y)
    (strict : ∀ i j, i < j → (termRank S).r (Y.cut j) < (termRank S).r (X.cut i))
    (sub : (plus (realized S) A X).cut 0 ≤ (plus (realized S) B Y).cut 0)
    (t : ℝ) : A.cut t ≤ B.cut t := by
  have left := closedCuts (realized S) B measurable_fst (xmass (realized S) B Y)
  conv_rhs => rw [← congrFun left t]
  apply le_sInf
  rintro _ ⟨q,hq,rfl⟩
  have lim (t : ℝ) :
      Filter.Tendsto (fun n => (termRank S).r (B.cut (t-width n)))
        Filter.atTop (nhds ((termRank S).r (B.cut t))) := by
    simp_rw [xmass (realized S) B Y]
    simpa only [one_mul] using closedTail (law (realized S) B Y) measurable_fst t zero_lt_one
  exact rectangleUnion h dis (a t) (p q) (x (0-t)) (y (0-q))
    ((sumCut_lower A.anti X.anti 0 t).trans
      (sub.trans (sumCut_upper (realized S).strict B.anti Y.anti lim 0 q)))
    (strict _ _ (by linarith))

theorem normalStrict {v : ℝ≥0} (hv : v ≠ 0) (u : Normal X v) (w : Normal Y v)
    (i j : ℝ) (ij : i < j) : (termRank S).r (Y.cut j) < (termRank S).r (X.cut i) := by
  rw [w,u]
  have z : gaussianReal 0 v (Ico i j) ≠ 0 := by
    intro e
    have o := gaussianReal_absolutelyContinuous' 0 hv e
    have k := congrArg ENNReal.toReal o
    change volume.real (Ico i j) = (0:ENNReal).toReal at k
    rw [Real.volume_real_Ico_of_le ij.le, ENNReal.toReal_zero] at k
    linarith
  have pos : 0 < (gaussianReal 0 v).real (Ico i j) :=
    ENNReal.toReal_pos z (measure_ne_top _ _)
  rwa [← Ici_diff_Ici, measureReal_diff (Ici_subset_Ici.mpr ij.le) measurableSet_Ici,
    sub_pos] at pos

include h in
theorem medianRecovery (dis : Disjoint b c) (a : Based b A) (x : Based c X)
    (p : Based b B) (y : Based c Y) {v : ℝ≥0} (hv : v ≠ 0)
    (fx : Normal X v) (fy : Normal Y v)
    (eq : (plus (realized S) A X).cut 0 = (plus (realized S) B Y).cut 0) : A = B :=
  Flag.ext fun t => le_antisymm (medianOrder h dis a x p y (normalStrict hv fx fy) eq.le t)
    (medianOrder h dis p y a x (normalStrict hv fy fx) eq.ge t)

#print axioms rectangleUnion
#print axioms medianOrder
#print axioms medianRecovery
end
end Graviterra.GridMetric

